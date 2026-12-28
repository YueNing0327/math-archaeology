// Exact Hamiltonian cut propagation, over small prime fields. See ring-clock-flow.md.
// PowerShell 7: Add-Type -Path ./verify_ring_clock_flow.cs -CompilerOptions '/optimize','/checked+'
// [ClockFlow]::Run(25,1009,"C",211)
// Each line of output: indices i j k, then the residue of [E_i,[E_j,F_k]].
// E=partial_3, F=partial_5, A=[E,F], X_i=ad(A)^i X.
// Supply 8*level+14 instead of 8*level+11 to take one additional [L,E].
using System;
using System.Collections.Generic;
using System.Linq;

public sealed partial class ClockFlow
{
    int P, L, N, weight3, tau, third, columns;
    const int E=3, F=5, A=8;
    int[] inv;
    int[,] choose;
    int Mod(long x) { int a=(int)(x%P); return a<0?a+P:a; }
    int Fr(int x,int y=1) { return Mod((long)x*inv[y%P]); }
    int R(int x,int n) {
        int a=1;
        for(int i=0;i<n;i++) a=Mod((long)a*tau%P*(x+i));
        return a;
    }
    static void Check(bool ok,string msg){if(!ok) throw new Exception(msg);}
    sealed class Word
    {
        public int h,i,j,r,id,cost,len,wt,count,extra3;
        public int[] K, adK, powers;
        public int U,B,adU,adB,adZ;
        public int[][] powH;
        public int[] values;
        public Term[] splits;
        public Word(int h,int i,int j,int r) {
            this.h=h;this.i=i;this.j=j;this.r=r;
            count=(i>=0?1:0)+(j>=0?1:0);
            len=Math.Max(0,i)+Math.Max(0,j)+r;
            // Mask h: 1 = initial gap variation, 2 = one extra outer E.
            cost=8*len+3*count+((h&2)!=0?3:0);
        }
    }
    struct Term
    {
        public Word l,r;
        public int c;
        public Term(Word l,Word r,int c){this.l=l;this.r=r;this.c=c;}
    }
    sealed class Field
    {
        public int[] flow, adj, trans, derivative, partial;
        public int u,b,z,du,db,uu,ub,bu,bb,zu,zb;
        public Field(int width,int count) {
            partial=new int[count];
            flow=new int[width];adj=new int[width];trans=new int[width];derivative=new int[width];
        }
    }
    List<Word> words=new List<Word>();
    Dictionary<(int,int,int,int),Word> index=new Dictionary<(int,int,int,int),Word>();
    Field[][] fields;
    Word W(int h,int i,int j,int r){return index[(h,i,j,r)];}
    void Setup(int limit,int prime,string tag,int maxWeight,int spill=0,int direction=0)
    {
        L=limit;P=prime;N=maxWeight;
        Check((N==8*L+11 || N==8*L+14) && L>=0 && L<=30 && P>2*N+24 && (P==1009||P==1013),"range");
        Check(spill>=0 && direction>=0 && P>2*(N+Math.Max(spill,direction))+24,"extended range");
        Check(tag=="C"||tag=="a"||tag=="Z","output");
        inv=new int[P]; inv[1]=1;
        for(int i=2;i<P;i++){inv[i]=Mod(-(long)(P/i)*inv[P%i]);Check(inv[i]!=0,"prime");}
        third=inv[3];tau=Fr(3,2);
        choose=new int[L+1,L+1];
        for(int i=0;i<=L;i++){
            choose[i,0]=1;
            for(int j=1;j<=i;j++)choose[i,j]=Mod(choose[i-1,j]+choose[i-1,j-1]);
        }
        int variation=tag=="Z"?1:0;
        weight3=3*N+variation*4;
        columns=weight3+8+3*direction;
        int maskLimit=variation+(N==8*L+14?2:0)+(direction>0?4:0);
        N+=spill;
        for(int h=0;h<=maskLimit;h++)if((h&maskLimit)==h)
        for(int i=-1;i<=L;i++)
        for(int j=-1;j<=(i<0?-1:L-i);j++)
        for(int r=0;r+Math.Max(i,0)+Math.Max(j,0)<=L;r++){
            var w=new Word(h,i,j,r);
            words.Add(w);index.Add((h,i,j,r),w);
        }
        // e_i e_j A^r, omitting negative indices. Evaluate positive r before the r=0 rows.
        words=words.OrderBy(w=>w.len+w.count+w.h).ThenBy(w=>w.count).ThenByDescending(w=>w.r).ToList();
        fields=new Field[9][];
        foreach(int d in new[]{E,F,A})fields[d]=new Field[words.Count];
        BuildCircuit();
        for(int id=0;id<words.Count;id++){
            Word w=words[id];w.id=id;
            w.extra3=4*(w.h&1)+((w.h&4)!=0?3*direction:0);
            w.wt=Mod(w.cost+(long)w.extra3*third);
            w.K=new int[N+1];w.adK=new int[N+1];
            w.values=new int[ops.Count];
            w.powH=new int[6][];
            for(int i=0;i<6;i++)w.powH[i]=new int[N+1-w.cost];
            w.powers=new int[columns*6];
            var parts=new List<Term>();
            for(int h=0;h<=w.h;h++)if((h&w.h)==h)
            for(int r=0;r<=w.r;r++)
            for(int mask=0;mask<(1<<w.count);mask++){
                int a=-1,b=-1,c=-1,d=-1;
                if(w.i>=0){if((mask&1)==0)a=w.i;else c=w.i;}
                if(w.j>=0){
                    if((mask&2)==0){if(a<0)a=w.j;else b=w.j;}
                    else {if(c<0)c=w.j;else d=w.j;}
                }
                var left=W(h,a,b,r); var right=W(w.h-h,c,d,w.r-r);
                Check(left.id<=id && right.id<=id,"word order");
                parts.Add(new Term(left,right,choose[w.r,r]));
            }
            w.splits=parts.ToArray();
        }
        Word root=W(0,-1,-1,0);
        root.U=1;root.B=Fr(-1,4);
        root.adU=tag=="C"?2:tag=="a"?Fr(3,4):Fr(1,2);
        root.adB=tag=="a"?1:0;
        root.adZ=variation;
        Initial(root,variation>0?W(1,-1,-1,0):null);
    }

    // K(y,y+h) - log(h). Initial q=1-(1-3y/2)^(2/3).
    void Initial(Word root,Word pert) {
        int[] f=new int[N+1];f[0]=1;
        int v=1,u=1;
        for(int j=1;j<=N;j++){
            f[j]=Mod((long)f[j-1]*(3*j-2)%P*inv[2*j+2]);
            long coeff=(long)j*f[j];
            for(int k=1;k<j;k++)coeff-=(long)k*root.K[k]*f[j-k];
            // Keep the logarithm of (q(y+h)-q(y))/(h*q'(y)) until the loop ends.
            root.K[j]=Mod((long)Mod(coeff)*inv[j]);
            if(pert!=null){
                v=Mod((long)v*(3*j-1)%P*inv[2*j]);
                u=Mod((long)u*(3*j+1)%P*inv[2*j]);
                pert.K[j]=Mod(u-2*v);
            }
        }
        int t=1;
        for(int j=1;j<=N;j++){
            t=Mod(t*tau);
            root.K[j]=Mod(root.K[j]-(long)t*inv[6*j%P]);
        }
        Check(root.K[1]==0 && root.K[2]==Fr(-5,96),"initial K");
    }

    // Scalar circuits for the small Hamiltonians. Leaves are spatial derivatives.
    struct Op {
        public int a,b,k;
        public Op(int a,int b,int k){this.a=a;this.b=b;this.k=k;}
    }
    List<Op> ops=new List<Op>();
    int[][] output=new int[9][];
    int New(int a,int b,int k) {ops.Add(new Op(a,b,k));return ops.Count-1;}
    int Leaf(int j,int r){return New(j,r,-1);}
    int Prod(int a,int b){return New(a,b,-2);}
    int Sum(params int[] terms) {
        int x=0;
        for(int i=0;i<terms.Length;i+=3)x=New(x,terms[i+2],Fr(terms[i],terms[i+1]));
        return x;
    }
    void BuildCircuit(){
        New(0,0,0);New(0,0,0);
        int a=Leaf(2,0), a1=Leaf(2,1), a2=Leaf(2,2), a3=Leaf(2,3), a4=Leaf(2,4),
            a5=Leaf(2,5), a6=Leaf(2,6);
        int c=Leaf(4,0),c1=Leaf(4,1),c2=Leaf(4,2),c3=Leaf(4,3),c4=Leaf(4,4);
        int d1=Leaf(6,1),d2=Leaf(6,2);
        int aa=Prod(a,a),ab=Prod(a,a1),ac=Prod(a,a2),bb=Prod(a1,a1);
        output[E]=new[]{Sum(3,2,a1),Sum(-2,1,a),0,Sum(-1,3,1),0,0};
        output[F]=new[]{Sum(20,1,ab,5,6,a3,5,2,c1),Sum(-8,1,aa,-9,4,a2,-4,1,c),
                        Sum(5,2,a1),Sum(-4,1,a),0,Sum(-1,5,1)};
        output[A]=new[]{
            Sum(-28,1,Prod(aa,a2),-40,1,Prod(a,bb),23,4,Prod(a,a4),-12,1,Prod(a,c2),
                1429,24,Prod(a1,a3),-9,1,Prod(a1,c1),111,2,Prod(a2,a2),4,1,Prod(a2,c),
                -211,720,a6,41,24,c4,1,1,d2),
            Sum(120,1,Prod(aa,a1),-65,3,Prod(a,a3),24,1,Prod(a,c1),-117,1,Prod(a1,a2),
                -16,1,Prod(a1,c),43,48,a5,-41,12,c3,-2,1,d1),
            Sum(18,1,ac,15,1,bb,-15,8,a4),Sum(-40,1,ab,47,12,a3),
            Sum(-1,1,a2),Sum(2,1,a1)};
    }
    void Scalars(Word w){
        int[] val=w.values;
        val[1]=w.id==0?1:0;
        for(int i=2;i<ops.Count;i++){
            Op op=ops[i];
            if(op.k==-1) val[i]=Mod(w.K[op.a]*R(w.wt+op.a,op.b));
            else if(op.k==-2){
                long total=0;
                foreach(var t in w.splits)total+=(long)t.l.values[op.a]*t.r.values[op.b]*t.c;
                val[i]=Mod(total);
            }
            else val[i]=Mod(val[op.a]+op.k*val[op.b]);
        }
        // [w] U^s b^j, with U=(1-3y/2)^(-1/3).
        int[] buf=w.powers;
        buf[0]=val[1];
        for(int i=1;i<buf.Length;i++){
            bool step=i%columns!=0;
            int prev=step?i-1:i-columns;
            long total=0;
            foreach(var t in w.splits)
                total+=(long)t.l.powers[prev]*(step?t.r.U:t.r.B)*t.c;
            buf[i]=Mod(total);
        }
    }
    // Pull a cotangent through the scalar circuit at complementary grade delta.
    void Back(Word w,int D,int delta,int[] grad){
        var field=fields[D][w.id];
        var adj=field.adj;
        var partial=field.partial;
        for(int i=ops.Count-1;i>=2;i--){
            Op op=ops[i];
            int g=partial[i]=Mod(grad[i]);
            if(op.k==-1) adj[op.a]=Mod(adj[op.a]+g*R(delta+op.a,op.b));
            else if(op.k==-2){
                long p=0,q=0;
                foreach(var t in w.splits){
                    long u=(long)fields[D][t.l.id].partial[i]*t.c;
                    p+=u*t.r.values[op.b];q+=u*t.r.values[op.a];
                }
                grad[op.a]+=Mod(p);grad[op.b]+=Mod(q);
            }
            else {grad[op.a]+=g;grad[op.b]+=Mod(g*op.k);}
        }
    }

    void StartH(Word w) {
        var h=w.powH;
        int n=N-w.cost;
        h[0][0]=w.values[1];
        h[1][0]=w.values[1];
        for(int i=2;i<=n;i++)
            h[1][i]=Mod(i*w.K[i]-(long)tau*(w.wt+i-1)%P*w.K[i-1]);
        long[] tmp=new long[n+1];
        for(int k=2;k<=5;k++){
            Array.Clear(tmp,0,tmp.Length);
            foreach(var t in w.splits){
                int[] a=t.l.powH[k-1],b=t.r.powH[1];
                for(int i=0;i<=n;i++){
                    int factor=a[i]*t.c;
                    if(factor==0)continue;
                    for(int j=0;j<=n-i;j++)tmp[i+j]+=(long)factor*b[j];
                }
            }
            for(int i=0;i<=n;i++)h[k][i]=Mod(tmp[i]);
        }
    }

    // Endpoint field and its 2-column Jacobian at U,b. alpha_Z is constant.
    void Endpoints(Word w,int D,Field f) {
        long U=0,B=0,Z=0,uu=0,ub=0,bu=0,bb=0,zu=0,zb=0;
        var lut=output[D];
        foreach(var t in w.splits){
            int[] values=t.l.values, pw=t.r.powers;
            for(int k=0;k<=5;k++){
                if(values[lut[k]]==0) continue;
                int l=3*(D-k+t.l.cost)+t.l.extra3;
                int n=k*columns+l;
                long x=Mod((long)t.c*values[lut[k]]*inv[2]);
                long g=-k*x, r=l*x, q=2*(1-k)*x;
                if(k>0){
                    U+=g*pw[n+4-columns];
                    uu+=g*(l+4)*pw[n+3-columns];
                    if(k>1)ub+=g*(k-1)*pw[n+4-2*columns];
                    bb+=r*k*pw[n+3-columns];
                    zb+=q*k*pw[n-columns];
                }
                B+=r*pw[n+3];
                bu+=r*(l+3)*pw[n+2];
                Z+=q*pw[n];
                if(l>0)zu+=q*l*pw[n-1];
            }
        }
        f.u=Mod(U); f.b=Mod(B); f.z=Mod(Z);
        f.uu=Mod(uu); f.ub=Mod(ub); f.bu=Mod(bu); f.bb=Mod(bb); f.zu=Mod(zu); f.zb=Mod(zb);
    }
    void Forward(Word w,int D,Field f){
        Endpoints(w,D,f);
        int n=N-w.cost-D;
        var coeff=output[D];
        long[] accum=new long[n+6], dif=new long[n+6];
        foreach(var t in w.splits){
            for(int k=0;k<=5;k++){
                int a=t.c*t.l.values[coeff[k]]*((k&1)==0?1:-1);
                if(a==0)continue;
                var x=t.r.powH[k];
                for(int j=0;j<=n+k;j++)accum[5+j-k]+=(long)a*x[j];
                if(k>0 && D!=F){
                    x=t.r.powH[k-1];
                    for(int j=0;j<=n+k;j++)dif[5+j-k]+=(long)(a*k)*x[j];
                }
            }
        }
        int[] sv=f.flow;
        for(int i=-5;i<=n;i++){
            int val=Mod(accum[i+5]);
            f.derivative[i+5]=Mod(dif[i+5]);
            if(i>=2)sv[i]+=val;
            int x=(i&1)==0?val:-val;
            for(int j=i;j<=n;j++){
                if(j>=2)sv[j]+=x;
                x=Mod((long)x*(D+i+w.wt+j-i)%P*tau%P*inv[j+1-i]);
            }
        }
        for(int i=2;i<=n;i++)sv[i]=Mod(sv[i]);
    }
    void Reverse(Word w,int D,Field f){
        int delta=Mod((long)weight3*third-w.wt-D);
        int n=w.cost+D;
        for(int i=-5;i<=w.cost;i++){
            int x=1;
            long sum=0;
            for(int j=i;j<=w.cost;j++){
                if(j>=2)sum+=(long)x*w.adK[j];
                x=Mod((long)x*(D+delta+j)%P*tau%P*inv[j+1-i]);
            }
            f.trans[i+5]=Mod((i>=2?w.adK[i]:0)+((i&1)==0?sum:-sum));
        }
        long[] g=new long[n+2],sg=new long[6];
        long du=0,db=0;
        foreach(var t in w.splits){
            Word a=t.l,b=t.r;
            var x=fields[D][a.id].trans;
            var y=fields[D][b.id];
            du+=(long)t.c*((long)a.adU*y.uu+(long)a.adB*y.bu+(long)a.adZ*y.zu);
            db+=(long)t.c*((long)a.adU*y.ub+(long)a.adB*y.bb+(long)a.adZ*y.zb);
            for(int k=0;k<=5;k++){
                if(output[D][k]==0)continue;
                int l=weight3-3*(k+w.cost)-4*(w.h&1);
                int pos=k*columns+l;
                long z=(long)a.adB*l*b.powers[pos+3]+(long)a.adZ*2*(1-k)*b.powers[pos];
                if(k>0)z-=(long)a.adU*k*b.powers[pos+4-columns];
                long r=0;
                for(int j=0;j<=a.cost+k;j++)r+=(long)x[j+5-k]*b.powH[k][j];
                sg[k]+=t.c*(Mod(z)*inv[2]+((k&1)==0?r:-r));
            }
            var q=y.derivative;
            for(int i=-5;i<=a.cost;i++){
                int c=t.c*x[i+5];
                if(c==0)continue;
                for(int j=2;j<=i+Math.Min(5,D);j++)g[j]+=(long)c*q[5+i-j];
            }
        }
        f.du=Mod(du);f.db=Mod(db);
        for(int j=2;j<=n;j++)
            f.adj[j]=Mod((long)j*Mod(g[j])-(long)tau*(j+delta)%P*Mod(g[j+1]));
        int[] grad=new int[ops.Count];
        for(int i=0;i<=5;i++)grad[output[D][i]]+=Mod(sg[i]);
        Back(w,D,delta,grad);
    }

    void Integrate(Word w,bool primal=false){
        if(w.r>0){
            var past=W(w.h,w.i,w.j,w.r-1);
            Copy(w,fields[A][past.id]);
        } else if(w.count>0){
            int j=w.count==1?w.i:w.j;
            int i=w.count==1?-1:w.i;
            Copy(w,fields[E][W(w.h,i,-1,j).id]);
            for(int k=0;k<j;k++){
                var x=i<0?W(w.h,k,-1,j-k):W(w.h,i,k,j-k);
                int c=choose[j,k];
                w.U=Mod(w.U-c*x.U);w.B=Mod(w.B-c*x.B);
                w.adU=Mod(w.adU-c*x.adU);w.adB=Mod(w.adB-c*x.adB);
                for(int a=2;a<=N-w.cost;a++)w.K[a]=Mod(w.K[a]-c*x.K[a]);
                for(int a=2;a<=w.cost;a++)w.adK[a]=Mod(w.adK[a]-c*x.adK[a]);
            }
        }
        if(w.count==0 && w.r==0 && (w.h&2)!=0)
            Copy(w,fields[E][W(w.h-2,-1,-1,0).id]);
        if(w.cost>=2)Check(w.adK[w.cost]==0,"top cotangent degree");
        Scalars(w);StartH(w);
        foreach(int d in new[]{A,E,F}){
            if((d==A && w.len==L)||(d==E && w.count==2))continue;
            Field field=fields[d][w.id]=new Field(N+6,ops.Count);
            Forward(w,d,field);
            if(!primal && d!=F)Reverse(w,d,field);
        }
    }
    void Copy(Word w,Field f){
        w.U=f.u;w.B=f.b;
        w.adU=Mod(-f.du);w.adB=Mod(-f.db);
        for(int i=2;i<=N-w.cost;i++)w.K[i]=f.flow[i];
        for(int i=2;i<=w.cost;i++)w.adK[i]=Mod(-f.adj[i]);
    }
    int Read(Word w) {
        long y=0;
        foreach(var t in w.splits) {
            var f=fields[F][t.r.id];
            Word u=t.l;
            long res=(long)u.adU*f.u+(long)u.adB*f.b+(long)u.adZ*f.z;
            for(int i=2;i<=u.cost;i++)res+=(long)u.adK[i]*f.flow[i];
            y+=res*t.c;
        }
        return Mod((L&1)==0?y:-y);
    }
    public static string[] Run(int level,int prime,string tag,int maxWeight) {
        ClockFlow s=new ClockFlow();
        s.Setup(level,prime,tag,maxWeight);
        foreach(Word w in s.words)s.Integrate(w);
        var lines=new List<string>();
        for(int i=0;i<=level;i++)for(int j=0;j+i<=level;j++){
            int k=level-i-j;
            lines.Add(i+" "+j+" "+k+" "+s.Read(s.W((tag=="Z"?1:0)+(maxWeight==8*level+14?2:0),i,j,k)));
        }
        return lines.ToArray();
    }
}
