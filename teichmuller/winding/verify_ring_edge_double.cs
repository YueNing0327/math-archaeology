// Finite numerical experiment only, not a proof of a joint limit.
// PowerShell 7: Add-Type -Path ./verify_ring_edge_double.cs
//              [EdgeDouble]::Run(8192, 64)
//              [EdgeDouble]::Demo()
//              [EdgeDouble]::Large()
//
// "raw" is the count below -sqrt(2), i.e. negative finite edge coordinates.
// "turn" is a different, diagnostic count. With a_i=1/(z-x_i), L=sum a_i-Nz,
// the finite equilibrium identity of ring-edge-family.md gives exactly
// L^2+(1-2 eta)L' = N^2(z^2-2)+(2 eta-1)N
//                  +eta [a_1^2+a_N^2+sum (a_i-a_{i+1})^2].
// "turn" uses the LEFT ZERO of the polynomial part, not the original edge.
// In z=-sqrt(2)+(beta/N)^(2/3) u/sqrt(2), beta=eta-1/2>0, the polynomial
// divided by 2 N^(4/3) beta^(2/3) is -u+s+s^2 u^2/4, s=(beta/N)^(1/3).
// Hence even a small eta/N can move this zero noticeably on the u-scale.
// No assumption about the other terms or the convergence rate is made.
using System;
using System.Threading.Tasks;

public sealed class EdgeDouble
{
    // The unknowns solve Nx_i = sum_{j!=i} w_ij / (x_i-x_j).
    // Weights are 1, plus eta on the nearest neighbours only.
    // N is a power of two for the rank-block tree, not a model restriction.
    const int Near = 12;
    const int Terms = 10;
    readonly int n;
    readonly double eta;
    readonly double[] x, force, diagonal, lower, pivot;
    readonly double[] centre, blockSum, blockAction, moment, weight;
    readonly double[] step, residual, direction, preconditioned, image;

    EdgeDouble(int size, double extra)
    {
        if (size < 64 || (size & (size-1)) != 0 || extra <= 0 || extra >= size)
            throw new ArgumentException("Need power-of-two N >= 64 and 0 < eta < N.");
        n = size;
        eta = extra;
        x = new double[n]; force = new double[n]; diagonal = new double[n];
        lower = new double[n]; pivot = new double[n];
        centre = new double[2*n]; blockSum = new double[2*n];
        blockAction = new double[2*n]; moment = new double[2*n*Terms];
        weight = new double[2*n*Near];
        step = new double[n]; residual = new double[n]; direction = new double[n];
        preconditioned = new double[n]; image = new double[n];
        for (int i=0; i<n/2; ++i)
        {
            double lo=0, hi=Math.PI/2;
            for (int k=0; k<52; ++k)
            {
                double a=(lo+hi)/2;
                if ((a-0.5*Math.Sin(2*a))*n < (i+0.5)*Math.PI) lo=a;
                else hi=a;
            }
            x[i]=-Math.Sqrt(2)*Math.Cos((lo+hi)/2);
            x[n-i-1]=-x[i];
        }
    }

    // All pairs with rank distance < Near are processed at the leaf level.
    // For all others use the coarsest dyadic level with cell separation
    // >= Near. Distinct cells in this list have parents closer than Near.
    int End(int a, int count) => Math.Min(2*Near+(a&~1), count);

    void Build()
    {
        for (int i=0; i<n; ++i)
        {
            centre[n+i]=x[i];
            force[i]=-n*x[i];
            diagonal[i]=n;
            pivot[i]=n;
        }
        for (int a=0; a<n; ++a)
        {
            for (int b=a+1; b<Math.Min(n,a+Near); ++b)
            {
                double u=1/(x[b]-x[a]);
                double val=(b==a+1 ? 1+eta : 1)*u;
                force[a]-=val; force[b]+=val;
                if (b==a+1)
                {
                    lower[b]=-val*u;
                    pivot[a]-=lower[b]; pivot[b]-=lower[b];
                }
            }
            for (int b=a+Near; b<End(a,n); ++b)
            {
                double u=1/(x[b]-x[a]);
                force[a]-=u; force[b]+=u;
            }
        }
        Array.Clear(blockAction,0,2*n);
        for (int count=n, width=1; count>Near; count/=2, width*=2)
        {
            if (width>1)
            {
                for (int a=0; a<count; ++a)
                {
                    int i0=a*width, i1=i0+width, off=(count+a)*Terms;
                    double c=centre[count+a]=(x[i0]+x[i1-1])/2;
                    Array.Clear(moment,off,Terms);
                    for (int i=i0; i<i1; ++i)
                    {
                        double z=x[i]-c, m=1;
                        for (int k=0; k<Terms; ++k) { moment[off+k]+=m; m*=z; }
                    }
                }
            }
            for (int a=0; a<count; ++a)
            {
                int index=(count+a)*Near;
                for (int b=a+Near; b<End(a,count); ++b)
                {
                    double u=1/(centre[count+a]-centre[count+b]);
                    weight[index++]=u*u;
                    blockAction[count+a]+=width*u*u;
                    blockAction[count+b]+=width*u*u;
                    if (width==1) continue;
                    AddForce(a,b,width,count);
                    AddForce(b,a,width,count);
                }
            }
        }
        // Approximate Hessian: exact tridiagonal neighbour term, and
        // constant symmetric positive weights for each remaining block.
        for (int a=2; a<2*n; ++a) blockAction[a]+=blockAction[a/2];
        for (int a=0; a<n; ++a)
        {
            diagonal[a]+=blockAction[n+a];
            for (int b=a+1; b<Math.Min(n,a+Near); ++b)
            {
                double u=1/(x[b]-x[a]);
                double w=(b==a+1 ? 1+eta : 1)*u*u;
                diagonal[a]+=w; diagonal[b]+=w;
            }
        }
        // LDL^T factorization of the tridiagonal preconditioner.
        for (int i=1; i<n; ++i)
            pivot[i]-=lower[i]*lower[i]/pivot[i-1];
    }

    void AddForce(int target, int source, int width, int count)
    {
        int j=count+source, off=j*Terms;
        double c=centre[j];
        for (int i=target*width; i<(target+1)*width; ++i)
        {
            double u=1/(x[i]-c), v=moment[off+Terms-1];
            for (int k=Terms-2; k>=0; --k) v=moment[off+k]+u*v;
            force[i]+=u*v;
        }
    }

    void Apply()
    {
        Array.Copy(direction,0,blockSum,n,n);
        for (int j=n-1; j>=1; --j) blockSum[j]=blockSum[2*j]+blockSum[2*j+1];
        Array.Clear(blockAction,0,2*n);
        for (int count=n; count>Near; count/=2)
        {
            for (int a=0; a<count; ++a)
            {
                int index=(count+a)*Near;
                double sum=0;
                for (int b=a+Near; b<End(a,count); ++b)
                {
                    double w=weight[index++];
                    sum-=w*blockSum[count+b];
                    blockAction[count+b]-=w*blockSum[count+a];
                }
                blockAction[count+a]+=sum;
            }
        }
        for (int j=2; j<2*n; ++j) blockAction[j]+=blockAction[j/2];
        for (int a=0; a<n; ++a)
            image[a]=diagonal[a]*direction[a]+blockAction[n+a];
        for (int a=0; a<n; ++a)
            for (int b=a+1; b<Math.Min(n,a+Near); ++b)
            {
                double u=1/(x[b]-x[a]), w=(b==a+1 ? 1+eta : 1)*u*u;
                image[a]-=w*direction[b]; image[b]-=w*direction[a];
            }
    }

    double Precondition()
    {
        preconditioned[0]=residual[0]/pivot[0];
        for (int i=1; i<n; ++i)
            preconditioned[i]=(residual[i]-lower[i]*preconditioned[i-1])/pivot[i];
        for (int i=n-2; i>=0; --i)
            preconditioned[i]-=lower[i+1]*preconditioned[i+1]/pivot[i];
        double dot=0;
        for (int i=0; i<n; ++i) dot+=residual[i]*preconditioned[i];
        return dot;
    }

    void Iterate()
    {
        Array.Copy(force,residual,n);
        Array.Clear(step,0,n);
        double initial=Precondition(), norm=initial;
        Array.Copy(preconditioned,direction,n);
        for (int k=0; k<120 && norm>1e-10*initial; ++k)
        {
            Apply();
            double dot=0;
            for (int i=0; i<n; ++i) dot+=direction[i]*image[i];
            double alpha=norm/dot;
            for (int i=0; i<n; ++i)
            {
                step[i]+=alpha*direction[i];
                residual[i]-=alpha*image[i];
            }
            double next=Precondition();
            for (int i=0; i<n; ++i)
                direction[i]=preconditioned[i]+(next/norm)*direction[i];
            norm=next;
        }
        double factor=1;
        for (int i=1; i<n; ++i)
            if (step[i]<step[i-1])
                factor=Math.Min(factor,0.7*(x[i]-x[i-1])/(step[i-1]-step[i]));
        for (int i=0; i<n/2; ++i)
        {
            x[i]+=factor*0.5*(step[i]-step[n-1-i]);
            x[n-1-i]=-x[i];
        }
    }

    // Independent O(N^2) all-pair residual, without tree corrections.
    // Antisymmetry is enforced, so computing half the rows suffices.
    // At the maximum of x_i-x_i*, each 1/(x_i-x_j) <= 1/(x_i*-x_j*).
    // Thus ||x-x*||_infty <= max_i |force_i|/N in exact arithmetic.
    // These calculations use binary64, not certified interval arithmetic.
    double Check()
    {
        for (int i=1; i<n; ++i)
            if (!(x[i]>x[i-1])) throw new Exception("Order failure");
        Parallel.For(0,n/2,i=>{
            double u=0;
            for (int j=0; j<i; ++j) u+=1/(x[i]-x[j]);
            for (int j=i+1; j<n; ++j) u+=1/(x[i]-x[j]);
            if (i!=0) u+=eta/(x[i]-x[i-1]);
            u+=eta/(x[i]-x[i+1]);
            force[i]=u-n*x[i];
        });
        double err=0;
        for (int i=0; i<n/2; ++i) err=Math.Max(err,Math.Abs(force[i])/n);
        return err;
    }

    double Count(double threshold, double err, out int count)
    {
        count=0;
        while (count<n && x[count]<threshold) ++count;
        if (count==0 || count==n ||
            Math.Min(threshold-x[count-1],x[count]-threshold) <= 4*err)
            throw new Exception("Threshold not safely bracketed");
        // Interpolate the fractional count through mid-ranks i - 1/2.
        return count-0.5+(threshold-x[count-1])/(x[count]-x[count-1]);
    }

    public static void Run(int n, double eta)
    {
        var model=new EdgeDouble(n,eta);
        int iterations=0;
        while (iterations<24)
        {
            model.Build();
            double peak=0;
            foreach (double v in model.force) peak=Math.Max(peak,Math.Abs(v)/n);
            if (peak<1e-8) break;
            model.Iterate();
            ++iterations;
        }
        double err=model.Check();
        if (!(err<2e-7)) throw new Exception("Large residual: "+err);
        int raw, shifted;
        double r=model.Count(-Math.Sqrt(2),err,out raw);
        double s=model.Count(-Math.Sqrt(2-(2*eta-1)/n),err,out shifted);
        Console.WriteLine(FormattableString.Invariant(
            $"{n,6} {eta,5} {raw,5} {raw/eta,10:F6} {r/eta,10:F6} {shifted,5} {s/eta,10:F6} {err,10:E2} {iterations,2}"));
    }

    public static void Demo()
    {
        Header();
        foreach (int n in new[]{1024,4096,16384})
            foreach (int e in new[]{16,64,256}) Run(n,e);
    }

    public static void Large()
    {
        Header();
        foreach (int e in new[]{32,64,128,512}) Run(65536,e);
    }

    static void Header()
    {
        Console.WriteLine("     N   eta   raw    raw/eta    mid/eta  turn  t.mid/eta    resid/N it");
    }
}
