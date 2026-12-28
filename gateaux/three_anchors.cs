// Directed binary64 intervals. Coefficient data are supplied by three_anchors.py.
using System;
using System.IO;
using System.Collections.Generic;
using System.Numerics;
using System.Collections.Concurrent;
using System.Threading.Tasks;
using static System.Math;

public static class AnchorTripleTest
{
    static readonly int[] K={0,8,24,43,63,84,103,120,128};
    const double Goal=0.000998;
    static double D(double x)=>BitDecrement(x);
    static double U(double x)=>BitIncrement(x);
    static double UpRoot(double a)=>U(Sqrt(a));
    static double LoRoot(double a)=>Max(0,D(Sqrt(Max(a,0))));
    readonly struct I {
        public readonly double a,b;
        public I(double x,double y){a=x;b=y;}
        public I(BinaryReader r){a=r.ReadDouble();b=r.ReadDouble();}
        public double High=>Max(-a,b);
        public double Low=>Max(0,Max(a,-b));
        public double Sign=>a>0?1:b<0?-1:0;
        public I Sq=>new I(Max(0,D(Low*Low)),U(High*High));
        public static I operator +(I x,I y)=>new I(D(x.a+y.a),U(x.b+y.b));
        public static I operator -(I x,I y)=>new I(D(x.a-y.b),U(x.b-y.a));
        public static I operator -(I x)=>new I(-x.b,-x.a);
        public static I operator *(I x,I y){
            double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;
            return new I(D(Min(Min(p,q),Min(r,s))),U(Max(Max(p,q),Max(r,s))));
        }
        public I Over(I y) => this*new I(D(1/y.b),U(1/y.a));
        public I Half()=>new I(D(a*.5),U(b*.5));
    }
    readonly struct V {
        public readonly I a,b,c,d,e,f;
        public V(I x,I y,I z,I u=default,I v=default,I w=default){a=x;b=y;c=z;d=u;e=v;f=w;}
        public static V operator -(V x)=>new V(-x.a,-x.b,-x.c,-x.d,-x.e,-x.f);
        public static V operator -(V x,V y)=>new V(x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e,x.f-y.f);
        public static V operator *(I a,V x)=>new V(a*x.a,a*x.b,a*x.c,a*x.d,a*x.e,a*x.f);
        public I Dot(V v)=>a*v.a+b*v.b+c*v.c+d*v.d+e*v.e+f*v.f;
        public I Norm=>a.Sq+b.Sq+c.Sq+d.Sq+e.Sq+f.Sq;
        public V Mid()=>new V(Mid(a),Mid(b),Mid(c));
        static I Mid(I s){double p=.5*(s.a+s.b);return new I(p,p);}
        public V Cross(V v)=>new V(b*v.c-c*v.b,c*v.a-a*v.c,a*v.b-b*v.a,
                                     a*v.d-d*v.a,b*v.d-d*v.b,c*v.d-d*v.c);
        public I Volume(V w,bool first) {
            I s=(a*w.a+b*w.b+c*w.c).Sq;
            if(first)return s;
            return s+(a*w.e-b*w.d+d*w.c).Sq+(a*w.f-c*w.d-d*w.b).Sq+(b*w.f-c*w.e+d*w.a).Sq;
        }
    }
    class Basis {
        public int[] P;
        public I[] H=new I[9],Q=new I[99],E=new I[99];
        public Basis(int mask,BinaryReader br){
            List<int> l=new List<int>();
            for(int i=0;i<9;i++)if((mask>>i&1)==1)l.Add(i);
            P=l.ToArray();
            foreach(int i in P){
                H[i]=new I(br);
                foreach(int j in P){
                    Q[11*i+j]=new I(br);
                    if(i!=j)E[11*i+j]=new I(br);
                }
            }
        }
    }
    static Basis[] B=new Basis[512];
    static I[][] Original=new I[128][];
    static double[] Residue=new double[129];
    // Project Bernstein coefficients before taking their hull.
    static void Eliminate(Span<I> row,ref int mask,int i) {
        I t=row[i];Basis old=B[mask];mask^=1<<i;
        foreach(int k in B[mask].P)row[k]=row[k]-t*old.E[i*11+k];
        row[i]=t.Over(old.H[i]);
    }
    static I[] Transform(int t,int j,int k,int l) {
        I[] result=new I[108];Span<I> v=stackalloc I[9];
        for(int r=0;r<12;r++){
            for(int a=0;a<9;a++)v[a]=Original[t][12*a+r];
            int mask=511;
            Eliminate(v,ref mask,j);Eliminate(v,ref mask,k);Eliminate(v,ref mask,l);
            for(int a=0;a<9;a++)result[12*a+r]=v[a];
        }
        return result;
    }
    class Column {
        public I[] C=new I[9];
        public V R;
        public int m;
        public double e;
        Column[] children;
        public Column(I[] controls,int j,int k,int u,double error){
            m=511^(1<<j)^(1<<k)^(1<<u);e=error;
            for(int i=0;i<9;i++){
                double l=double.PositiveInfinity,h=double.NegativeInfinity;
                for(int n=12*i;n<12*i+12;n++){
                    l=Min(l,controls[n].a);h=Max(h,controls[n].b);
                }
                C[i]=new I(l,h);
            }
            R=new V(C[j],C[k],C[u]);
        }
        Column(Column w,int i){
            m=w.m;e=w.e;
            Array.Copy(w.C,C,9);
            Eliminate(C,ref m,i);R=new V(w.R.a,w.R.b,w.R.c,C[i]);
        }
        public Column Face(int i){
            children??=new Column[9];
            return children[i]??=new Column(this,i);
        }
    }
    class Box {
        public int j,k,u;
        public double t,width;
        public Column pixel;
        public Box lo,hi;
        I[] p;
        Box(int j,int k,int u,double t,double width,I[] p,double error){
            this.j=j;this.k=k;this.u=u;this.t=t;this.width=width;
            this.p=p;pixel=new Column(p,j,k,u,error);
        }
        public Box(int j,int k,int u,int t):this(j,k,u,t,1,Transform(t,j,k,u),
            Min(U(.000591114),U(Max(Residue[t],Residue[t+1])+.00002381))){}
        public void Split(){
            if(lo!=null)return;
            I[] l=new I[108],r=new I[108];
            Span<I> row=stackalloc I[12];
            for(int a=0;a<108;a+=12){
                p.AsSpan(a,12).CopyTo(row);
                for(int m=11;m>=0;m--){
                    l[a+11-m]=row[0];r[a+m]=row[m];
                    for(int i=0;i<m;i++)row[i]=(row[i]+row[i+1]).Half();
                }
            }
            lo=new Box(j,k,u,t,width/2,l,pixel.e);
            hi=new Box(j,k,u,t+width/2,width/2,r,pixel.e);
        }
    }
    class Layer {
        readonly int[] active=new int[9];
        readonly V[] factors=new V[12];
        readonly I[] length=new I[12];
        public readonly double[] corr=new double[144];
        public int n;
        public double b,scale,gamma;
        // Common direction on a whole box; w consists of point intervals.
        public static bool Low(V x,V y,V z,V w){
            double hi=Max(x.Dot(w).High,Max(y.Dot(w).High,z.Dot(w).High));
            return hi<=D(D(.000006)*LoRoot(w.Norm.a));
        }
        public bool Eval(Column x,Column y,Column z,int omit,bool first){
            bool three=omit<9;
            Basis a=B[x.m];
            n=0;
            foreach(int i in a.P)active[n++]=i;
            I delta;
            double fee=0;
            if(three){
                V r=x.R,s=y.R,t=z.R;
                // The three bivectors have Gram matrix adj([r,s,t]^T [r,s,t]).
                V h=s.Cross(t),k=t.Cross(r),l=r.Cross(s);
                delta=r.Volume(h,first);
                if(first){
                    if(UpRoot(r.Norm.b)<=D(.000006)||UpRoot(s.Norm.b)<=D(.000006)||UpRoot(t.Norm.b)<=D(.000006))return true;
                    if(delta.a<=0 || delta.b>4*delta.a){
                        if(Low(r,s,t,h.Mid())||Low(r,s,t,k.Mid())||Low(r,s,t,l.Mid()))return true;
                    }
                }
                foreach(int i in a.P)factors[i]=-x.C[i]*h-y.C[i]*k-z.C[i]*l;
                active[n++]=9;active[n++]=10;active[n++]=11;
                factors[9]=h;factors[10]=k;factors[11]=l;
            } else {
                Column u=omit==9?y:x,v=omit==11?y:z;
                V r=u.R,s=v.R;
                delta=r.Cross(s).Norm;
                foreach(int i in a.P)factors[i]=u.C[i]*s-v.C[i]*r;
                int one=omit==9?10:9,two=omit==11?10:11;
                active[n++]=one;active[n++]=two;
                factors[one]=-s;factors[two]=r;
            }
            double d=UpRoot(delta.b),dl=LoRoot(delta.a);
            double R=0,T=0,raw=double.PositiveInfinity,best=double.PositiveInfinity,wide=0;
            for(int it=0;it<n;it++){
                int i=active[it];
                I q=factors[i].Norm;
                if(i<9)q=q+delta*a.Q[12*i];
                double l=LoRoot(q.a),h=UpRoot(q.b);
                length[i]=new I(l,h);R=D(R+l);wide=Max(wide,l);
                if(i>=9){
                    double e=i==9?x.e:i==10?y.e:z.e;
                    fee=U(fee+U(h*U(e*e)));
                }
            }
            if(first && wide>0 && U(d/wide)<=D(.000006))return true;
            gamma=first?0:Min(U(.000252418),dl>0?U(fee/(2*dl)):double.PositiveInfinity);
            // Regular and desingularized two-column angle estimates.
            for(int it=0;it<n;it++){
                int i=active[it];
                for(int jt=0;jt<it;jt++){
                    int j=active[jt];
                    I q=factors[i].Dot(factors[j]);
                    if(i<9)q=q+delta*a.Q[i*11+j];
                    double c=q.High;
                    double l=D(length[i].a*length[j].a),h=U(length[i].b*length[j].b);
                    T=D(T+Max(0,D(l-c)));
                    if(l>0)raw=Min(raw,U(c/l));
                    corr[i*12+j]=q.Sign*Max(0,D(q.Low/h));
                    if(j>=9){
                        double den=three?LoRoot((j==10?x:i==10?z:y).R.Norm.a):1;
                        if(den>0)best=Min(best,U(U(h+c)/den));
                    } else if(i>=9) {
                        double den=Max(0,D(length[i].a*a.H[j].a));
                        if(three){
                            Column a1=i==9?y:x,a2=i==11?y:z;
                            V extra=a1.C[j]*a2.R-a2.C[j]*a1.R;
                            den=LoRoot(D(D(den*den)+extra.Norm.a));
                        } else {
                            double w=(i==active[n-2]?(omit==11?y:z):(omit==9?y:x)).C[j].Low;
                            den=LoRoot(D(D(den*den)+D(w*w)));
                        }
                        if(den>0)best=Min(best,U(U(h+c)/den));
                    }
                }
            }
            if(raw<1)best=Min(best,U(d*UpRoot(U(U(1+raw)/D(1-raw)))));
            double F=D(R+LoRoot(2*T));
            scale=F>0?U(d/F):double.PositiveInfinity;
            b=F>0?U(best/F):double.PositiveInfinity;
            return false;
        }
        double Neg(double r){
            return Min(b,U(scale*UpRoot(U(U(1-r)/D(1+r)))));
        }
        public double Sum(Layer first,double goal) {
            double t=U(first.b+b);
            if(U(t+gamma)>goal){
                for(int it=0;it<n;it++)for(int jt=0;jt<it;jt++){
                    int key=active[it]*12+active[jt];
                    double a=corr[key],c=first.corr[key];
                    if(a*c<0){
                        t=Min(t,Max(U(first.b+Neg(Abs(a))),U(first.Neg(Abs(c))+b)));
                    }
                }
            }
            return U(t+gamma);
        }
    }
    sealed class Sweep {
        Layer first=new Layer(),next=new Layer();
        public long count,shorts,maxdepth,unresolved;
        readonly Box[] cells=new Box[128];
        readonly int j,k,l;
        public string bad="";
        public Sweep(int j,int k,int l){
            this.j=j;this.k=k;this.l=l;
            for(int i=0;i<128;i++)cells[i]=new Box(j,k,l,i);
        }
        public double Test(Column x,Column y,Column z){
            if(first.Eval(x,y,z,-1,true)){shorts++;return 0;}
            if(U(first.b+U(.000984))<=D(Goal)){shorts++;return 0;}
            for(int it=0;it<9;it++){
                int i=it<3?it+9:B[x.m].P[it-3];
                next.Eval(i>=9?x:x.Face(i),i>=9?y:y.Face(i),i>=9?z:z.Face(i),i,false);
                double cost=next.Sum(first,D(Goal));
                if(!(cost<=D(Goal)))return cost;
            }
            return 0;
        }
        public void Visit(Box x,Box y,Box z,int depth=0){
            if(x.t>y.t+y.width)return;
            double value=Test(x.pixel,y.pixel,z.pixel);
            if(value<=D(Goal)){
                count++;maxdepth=Max(maxdepth,depth);return;
            }
            if(depth>=24){
                if(unresolved++==0)bad=FormattableString.Invariant($" lost t={x.t} u={y.t} v={z.t} upper={value*1e6:F3}");
                return;
            }
            if(x.width>=y.width && x.width>=z.width){
                x.Split();Visit(x.lo,y,z,depth+1);Visit(x.hi,y,z,depth+1);
            }
            else if(y.width>=z.width){
                y.Split();Visit(x,y.lo,z,depth+1);Visit(x,y.hi,z,depth+1);
            }
            else {
                z.Split();Visit(x,y,z.lo,depth+1);Visit(x,y,z.hi,depth+1);
            }
        }
        public void Compute(int a){
            for(int c=62;c<64;c++)for(int b=a;b<128;b++)Visit(cells[a],cells[b],cells[c]);
        }
    }
    public static void Run(byte[] buffer){
        if(!double.IsFinite(U(1.0)) || D(0)>=0 || U(0)<=0 || D(1)>=1 || U(1)<=1
          || D(Goal)>=Goal || 1.0+BitIncrement(0.0)!=1.0)throw new ArithmeticException();
        using var br=new BinaryReader(new MemoryStream(buffer));
        for(int i=0;i<512;i++)if(BitOperations.PopCount((uint)i)>=5)B[i]=new Basis(i,br);
        for(int i=0;i<=128;i++)Residue[i]=new I(br).b;
        for(int i=0;i<128;i++){
            I[] p=Original[i]=new I[108];for(int n=0;n<108;n++)p[n]=new I(br);
        }
        if(br.BaseStream.Position!=buffer.Length)throw new InvalidDataException();
        foreach(var (j,k,l) in new[]{(0,4,8)}){
            long count=0,shorts=0,unresolved=0,depth=0;
            Parallel.ForEach(Partitioner.Create(0,128,1),new ParallelOptions{MaxDegreeOfParallelism=5},index=>{
                int ai=index.Item1;
                int a=ai;
                var row=new Sweep(j,k,l);
                row.Compute(a);
                lock(B){
                    count+=row.count;shorts+=row.shorts;unresolved+=row.unresolved;
                    depth=Max(depth,row.maxdepth);
                    if(row.unresolved>0)throw new ArithmeticException(row.bad);
                }
            });
            Console.WriteLine($"Remove {K[j]},{K[k]},{K[l]}; two free in [0,128], third in [62,64].");
            Console.WriteLine($"Boxes {count} low {shorts} depth {depth} failed {unresolved}");
            Console.WriteLine("Bound C7 - z <= 0.000998 per unit mass.");
        }
    }
}
