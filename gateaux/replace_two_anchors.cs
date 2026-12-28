// Directed binary64 intervals. Coefficient data are supplied by replace_two_anchors.py.
using System;
using System.IO;
using System.Collections.Generic;
using System.Numerics;
using System.Collections.Concurrent;
using System.Threading.Tasks;
using static System.Math;

public static class AnchorPairTest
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
        public readonly I a,b,c;
        public V(I x,I y,I z){a=x;b=y;c=z;}
        public static V operator -(V x)=>new V(-x.a,-x.b,-x.c);
        public static V operator -(V x,V y)=>new V(x.a-y.a,x.b-y.b,x.c-y.c);
        public static V operator *(I a,V x)=>new V(a*x.a,a*x.b,a*x.c);
        public I Dot(V v)=>a*v.a+b*v.b+c*v.c;
        public I Norm=>a.Sq+b.Sq+c.Sq;
        public V Cross(V v)=>new V(b*v.c-c*v.b,c*v.a-a*v.c,a*v.b-b*v.a);
    }
    static I One=>new I(1,1);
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
    class Column {
        public I[] C=new I[9];
        public V R;
        public int m;
        public double e;
        Column[] children;
        public Column(I[] controls,int j,int k,double error){
            m=511;e=error;
            for(int i=0;i<9;i++){
                double l=double.PositiveInfinity,h=double.NegativeInfinity;
                for(int n=12*i;n<12*i+12;n++){
                    l=Min(l,controls[n].a);h=Max(h,controls[n].b);
                }
                C[i]=new I(l,h);
            }
            I a=drop(j); I b=drop(k);
            R=new V(a,b,default);
        }
        I drop(int i){
            I z=C[i];Basis old=B[m];m^=1<<i;
            foreach(int l in B[m].P)C[l]=C[l]-z*old.E[i*11+l];
            return z.Over(old.H[i]);
        }
        Column(Column w,int i){
            m=w.m;e=w.e;
            Array.Copy(w.C,C,9);
            I t=drop(i);R=new V(w.R.a,w.R.b,t);
        }
        public Column Face(int i){
            children??=new Column[9];
            return children[i]??=new Column(this,i);
        }
    }
    class Box {
        public int j,k;
        public double t,width;
        public Column pixel;
        public Box lo,hi;
        I[] p;
        Box(int j,int k,double t,double width,I[] p,double error){
            this.j=j;this.k=k;this.t=t;this.width=width;
            this.p=p;pixel=new Column(p,j,k,error);
        }
        public Box(int j,int k,int t):this(j,k,t,1,Original[t],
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
            lo=new Box(j,k,t,width/2,l,pixel.e);
            hi=new Box(j,k,t+width/2,width/2,r,pixel.e);
        }
    }
    class Layer {
        readonly int[] active=new int[9];
        readonly V[] factors=new V[11];
        readonly I[] length=new I[11];
        public readonly double[] corr=new double[121];
        public int n;
        public double b,scale,gamma;
        public double small;
        public bool Eval(Column x,Column y,bool first){
            bool both=x!=null && y!=null;
            Basis a=B[(x??y).m];
            n=0;
            foreach(int i in a.P)active[n++]=i;
            I delta;
            double fee=0;
            if(both){
                V r=x.R,s=y.R;
                delta=r.Cross(s).Norm;
                foreach(int i in a.P)factors[i]=x.C[i]*s-y.C[i]*r;
                active[n++]=9;active[n++]=10;
                factors[9]=-s;factors[10]=r;
            } else {
                Column z=x??y;
                delta=z.R.Norm;
                foreach(int i in a.P)factors[i]=new V(z.C[i],default,default);
                int h=x==null?10:9;
                active[n++]=h;factors[h]=new V(-One,default,default);
            }
            double d=UpRoot(delta.b),dl=LoRoot(delta.a);
            double R=0,T=0,raw=double.PositiveInfinity,best=double.PositiveInfinity,wide=0;
            double ux=x==null?0:U(x.e*x.e),uy=y==null?0:U(y.e*y.e);
            for(int it=0;it<n;it++){
                int i=active[it];
                I q=factors[i].Norm;
                if(i<9)q=q+delta*a.Q[12*i];
                double l=LoRoot(q.a),h=UpRoot(q.b);
                length[i]=new I(l,h); R=D(R+l);wide=Max(wide,l);
                if(i>=9)fee=U(fee+U(h*(i==9?ux:uy)));
            }
            small=wide>0?U(d/wide):double.PositiveInfinity;
            if(first && (small<=D(.000006) || UpRoot(x.R.Norm.b)<=D(.000006) ||
                                     UpRoot(y.R.Norm.b)<=D(.000006)))return true;
            gamma=first?0:Min(U(.000252418),dl>0?U(fee/(2*dl)):double.PositiveInfinity);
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
                    corr[i*11+j]=q.Sign*Max(0,D(q.Low/h));
                    if(i==10 && j==9)best=Min(best,U(h+c));
                    else if(i>=9) {
                        double den=D(length[i].a*a.H[j].a);
                        if(both) {
                            double w=(i==9?y:x).C[j].Low;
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
                    int key=active[it]*11+active[jt];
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
        int count,shorts,maxdepth,unresolved;
        readonly Box[] cells=new Box[128];
        readonly int j,k;
        string bad="";
        public Sweep(int j,int k){
            this.j=j;this.k=k;
            for(int i=0;i<128;i++)cells[i]=new Box(j,k,i);
        }
        public double Test(Column x,Column y){
            if(first.Eval(x,y,true)){shorts++;return 0;}
            if(U(first.b+U(.000984))<=D(Goal)){shorts++;return 0;}
            double bound=0;
            for(int it=0;it<9;it++){
                int i=it==0?9:it==1?10:B[x.m].P[it-2];
                Column p=i==9?null:i==10?x:x.Face(i);
                Column q=i==10?null:i==9?y:y.Face(i);
                next.Eval(p,q,false);
                double cost=next.Sum(first,D(Goal));
                if(!(cost<=D(Goal)))return cost;
                bound=Max(bound,cost);
            }
            return bound;
        }
        public void Visit(Box x,Box y,int depth=0){
            if(x.t>y.t+y.width)return;
            double value=Test(x.pixel,y.pixel);
            if(value<=D(Goal)){
                count++;maxdepth=Max(maxdepth,depth);return;
            }
            if(depth>=26){
                if(unresolved++==0)bad=FormattableString.Invariant($" lost t={x.t} u={y.t} upper={value*1e6:F3}");
                return;
            }
            if(x.width>=y.width){x.Split();Visit(x.lo,y,depth+1);Visit(x.hi,y,depth+1);}
            else {y.Split();Visit(x,y.lo,depth+1);Visit(x,y.hi,depth+1);}
        }
        public string Compute(){
            for(int a=0;a<128;a++)for(int b=a;b<128;b++)Visit(cells[a],cells[b]);
            if(unresolved!=0)throw new ArithmeticException($"{unresolved} failed: {bad}");
            return FormattableString.Invariant($"Remove {K[j],3},{K[k],3}  boxes {count} low {shorts} depth {maxdepth} failed {unresolved}")+bad;
        }
    }
    public static void Run(byte[] buffer){
        if(!double.IsFinite(U(1.0)) || D(0)>=0 || U(0)<=0 || D(1)>=1 || U(1)<=1
          || D(Goal)>=Goal || 1.0+BitIncrement(0.0)!=1.0)throw new ArithmeticException();
        using var br=new BinaryReader(new MemoryStream(buffer));
        for(int i=0;i<512;i++)if(BitOperations.PopCount((uint)i)>=6)B[i]=new Basis(i,br);
        for(int i=0;i<=128;i++)Residue[i]=new I(br).b;
        for(int i=0;i<128;i++){
            I[] p=Original[i]=new I[108];for(int n=0;n<108;n++)p[n]=new I(br);
        }
        if(br.BaseStream.Position!=buffer.Length)throw new InvalidDataException();
        var keys=new List<(int,int)>();
        for(int j=0;j<9;j++)for(int k=j+1;k<9;k++)keys.Add((j,k));
        string[] reports=new string[keys.Count];
        Parallel.ForEach(Partitioner.Create(0,keys.Count,1),new ParallelOptions{MaxDegreeOfParallelism=6},item=>{
            int l=item.Item1;
            var (j,k)=keys[l]; reports[l]=new Sweep(j,k).Compute();
        });
        foreach(var report in reports)Console.WriteLine(report);
        Console.WriteLine("All 36 pairs: C7 - z <= 0.000998 per unit mass.");
    }
}
