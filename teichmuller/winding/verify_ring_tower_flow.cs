// Compile together with verify_ring_clock_flow.cs. See ring-tower-transport.md.
// Reverse the linear dependence on the initial cotangent, computing the
// entire vector field, including higher coefficients of the evolving kernel.
using System;
using System.Collections.Generic;

public sealed partial class ClockFlow
{
    // A State pairs with (alpha_U,alpha_b,alpha_z,alpha_K[2],...).
    sealed class State
    {
        public int[] k;
        public int u,b,z;
        public State(int n) { k=new int[n+1]; }
        public int[] Pack(){
            int[] ans=new int[k.Length+1];
            ans[0]=u;ans[1]=b;ans[2]=z;
            Array.Copy(k,2,ans,3,k.Length-2);
            return ans;
        }
    }

    sealed class Pending
    {
        public long[] jet, gate;
        public State seed;
        public Pending(int n,int count){
            jet=new long[n+6];gate=new long[count];
        }
    }

    int spill, total3;
    State[] states;
    Pending[][] pending;

    void Plus(State s,int c,int u,int b,int z,int[] k){
        s.u=Mod(s.u+c*u);s.b=Mod(s.b+c*b);s.z=Mod(s.z+c*z);
        for(int j=2;j<s.k.Length;j++)s.k[j]=Mod(s.k[j]+c*k[j]);
    }

    // Start with the given linear combination of the final PBW slots.
    void Sources(int[] poly,int mask) {
        int pos=0;
        for(int i=0;i<=L;i++)for(int j=0;i+j<=L;j++){
            int k=L-i-j;
            int c=Mod(((L&1)==0?1:-1)*poly[pos++]);
            if(c==0)continue;
            foreach(var t in W(mask,i,j,k).splits){
                Field f=fields[F][t.r.id];
                Plus(states[t.l.id],Mod(c*t.c),f.u,f.b,f.z,f.flow);
            }
        }
        Check(pos==poly.Length,"polynomial coverage");
    }

    // Distribute a state to all earlier prefixes. A and E refer to the
    // small fields. The minus sign is that of the cotangent equation.
    void Scatter(Word w,int D, State s) {
        if(s.u==0 && s.b==0 && s.z==0 && Array.TrueForAll(s.k,x=>x==0) &&
           Array.TrueForAll(pending[D][w.id].gate,x=>x==0))return;
        int e=Mod((long)third*total3-w.wt-D);
        int n=spill+w.cost+D;
        Check(s.k.Length==n+1,"direction length");
        long[] gate=pending[D][w.id].gate;
        for(int h=2;h<ops.Count;h++){
            Op op=ops[h];
            if(op.k==-1){
                // The shared circuit contains leaves of higher degree than E needs.
                if(op.a<=n)gate[h]+=s.k[op.a]*R(e+op.a,op.b);
            }
            else if(op.k==-2){
                // Reverse through Back: the empty right factor is local.
                int a=Mod(gate[op.a]),b=Mod(gate[op.b]);
                foreach(var t in w.splits){
                    var val=t.r.values;
                    pending[D][t.l.id].gate[h]+=(long)t.c*(a*val[op.b]+b*val[op.a]);
                }
            } else gate[h]+=Mod(gate[op.a])+op.k*Mod(gate[op.b]);
        }
        int[] ds=new int[6],dh=new int[n+1];
        for(int k=0;k<=5;k++)ds[k]=Mod(gate[output[D][k]]);
        for(int i=2;i<=n;i++)
            dh[i]=Mod((long)i*s.k[i]-(long)tau*(i-1+e)%P*s.k[i-1]);
        foreach(var t in w.splits) {
            Word a=t.l,b=t.r;
            State x=states[a.id];
            Field f=fields[D][b.id];
            long u=(long)f.uu*s.u+(long)f.ub*s.b;
            long p=(long)f.bu*s.u+(long)f.bb*s.b;
            long z=(long)f.zu*s.u+(long)f.zb*s.b;
            int degree=spill+a.cost;
            var jet=pending[D][a.id].jet;
            for(int k=0;k<=5;k++){
                if(ds[k]==0)continue;
                int l=total3-3*(k+w.cost)-w.extra3;
                int m=k*columns+l;
                long y=Mod((long)ds[k]*inv[2]);
                if(k>0)u-=k*y*b.powers[m+4-columns];
                p+=l*y*b.powers[m+3];z+=2*(1-k)*y*b.powers[m];
                if(degree<2)continue;
                var pow=b.powH[k];
                int multiplier=Mod((long)t.c*ds[k]*((k&1)==0?1:-1));
                for(int j=0;j<=degree+k;j++)jet[j+5-k]+=(long)multiplier*pow[j];
            }
            x.u=Mod(x.u-t.c*u);x.b=Mod(x.b-t.c*p);x.z=Mod(x.z-t.c*z);
            if(degree<2)continue;
            var q=f.derivative;
            for(int j=2;j<=degree+Math.Min(5,D);j++){
                if(dh[j]==0)continue;
                int c=Mod((long)t.c*dh[j]);
                for(int r=0;r<=degree+5-j;r++)jet[r+j]+=(long)c*q[r];
            }
        }
    }

    void Gather(Word w,int D) {
        int n=w.cost+spill;
        if(n<2)return;
        var data=pending[D][w.id].jet;
        var x=states[w.id].k;
        int shift=Mod((long)total3*third-w.wt);
        for(int i=-5;i<=n;i++){
            int a=Mod(data[i+5]);
            if(a==0)continue;
            if(i>=2)x[i]-=a;
            if((i&1)!=0)a=-a;
            for(int j=i;j<=n;j++){
                if(j>=2)x[j]-=a;
                a=Mod((long)a*(shift+j)%P*tau%P*inv[j+1-i]);
            }
        }
        for(int j=2;j<=n;j++)x[j]=Mod(x[j]);
    }

    void Pass(Word w,int d, State s) {
        Pending p=pending[d][w.id];
        if(p.seed==null)p.seed=s;
        else Plus(p.seed,1,s.u,s.b,s.z,s.k);
    }

    int[] Pull(int[] poly,int mask,int weight) {
        total3=3*weight+W(mask,-1,-1,0).extra3;
        states=new State[words.Count];
        pending=new Pending[9][];
        foreach(int d in new[]{A,E})pending[d]=new Pending[words.Count];
        foreach(var w in words){
            if((w.h&mask)!=w.h)continue;
            states[w.id]=new State(spill+w.cost);
            foreach(int d in new[]{A,E})
                if(fields[d][w.id]!=null)
                    pending[d][w.id]=new Pending(spill+w.cost,ops.Count);
        }
        Sources(poly,mask);
        for(int id=words.Count-1;id>=0;id--){
            Word w=words[id];
            if((w.h&mask)!=w.h)continue;
            foreach(int d in new[]{A,E}){
                var p=pending[d][id];
                if(p==null)continue;
                if(p.seed!=null || !Array.TrueForAll(p.gate,x=>x==0))
                    Scatter(w,d,p.seed??new State(spill+w.cost+d));
                Gather(w,d);
            }
            State s=states[id];
            if(w.r>0)Pass(W(w.h,w.i,w.j,w.r-1),A,s);
            else if(w.count>0) {
                int j=w.count==1?w.i:w.j;
                int i=w.count==1?-1:w.i;
                Pass(W(w.h,i,-1,j),E,s);
                for(int k=0;k<j;k++){
                    var x=i<0?W(w.h,k,-1,j-k):W(w.h,i,k,j-k);
                    Plus(states[x.id],-choose[j,k],s.u,s.b,s.z,s.k);
                }
            }
            else if((w.h&2)!=0)Pass(W(w.h-2,-1,-1,0),E,s);
        }
        // Initial covector is independent of the extra directions.
        var result=states[0].Pack();
        pending=null;states=null;
        return result;
    }

    void SetInitial(int mask,int[] data){
        if(data==null)return;
        var t=W(mask,-1,-1,0);
        Check(data.Length>=N+2, "not enough kernel coefficients");
        t.U=data[0];t.B=data[1];
        for(int j=2;j<=N;j++)t.K[j]=data[j+1];
    }

    // A small independent route to [L,E], using E directly rather than a PBW slot.
    public static int[][] BasicE(int p,int spill,int other,int[] d0,int[] d1){
        Check(spill>=1,"output length");
        var s=new ClockFlow();
        s.Setup(0,p,"Z",11,spill,other);
        if(other!=0){s.SetInitial(4,d0);s.SetInitial(5,d1);}
        foreach(var w in s.words)if(w.count==0)s.Integrate(w,true);
        var outputPair=new int[2][];
        for(int i=0;i<2;i++){
            Field f=s.fields[E][s.W(i+(other>0?4:0),-1,-1,0).id];
            var a=new State(spill);
            s.Plus(a,1,f.u,f.b,f.z,f.flow);
            outputPair[i]=a.Pack();
        }
        return outputPair;
    }

    public static int[][] Transport(int level,int p,int weight,int[] poly,int spill,
                                  int other,int[] d0,int[] d1,bool variation){
        ClockFlow s=new ClockFlow();
        s.spill=spill;
        Check(spill>=1, "retain at least the endpoint coordinates");
        s.Setup(level,p,variation?"Z":"C",weight,spill,other);
        if(other!=0){
            s.SetInitial(4,d0);
            if(variation)s.SetInitial(5,d1);
        }
        foreach(var w in s.words)s.Integrate(w,true);
        int mask=(other>0?4:0)+(weight==8*level+14?2:0);
        var x=s.Pull(poly,mask,weight);
        var y=variation?s.Pull(poly,mask+1,weight):null;
        return new[]{x,y};
    }
}
