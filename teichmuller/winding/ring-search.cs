using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

// Companion to verify_ring_search.py. Compile with checked 64-bit arithmetic.
public static class RingWindowSearch {
    const long R=1000000L;
    sealed class Test {
        public readonly long[] baseVal;
        public readonly long[][] columns, bound;
        public Test(long[][] v, long[][] y, int n, long B) {
            int k=v.Length, m=k/2;
            var z=new long[k];
            baseVal=new long[n]; columns=new long[n][]; bound=new long[n][];
            for(int i=0;i<n;i++) columns[i]=new long[n];
            var low=new long[n]; var high=new long[n];
            // For a fixed integer test row y_i, subtract z[k-1] * sum x.
            // The residual on the unknown tail costs at most [low,high].
            for(int i=0;i<n;i++) {
                for(int t=0;t<k;t++) z[t]=R*v[i][t];
                for(int j=n;j<k;j++) {
                    long a=y[i][j];
                    if(a==0) continue;
                    for(int t=0;t<k;t++) z[t]-=a*v[j][t];
                }
                long h=z[k-1]; baseVal[i]=h*m;
                for(int t=0;t<n;t++) columns[t][i]=z[t]-h;
                for(int t=n;t<k;t++) {
                    low[i]+=Math.Min(0L,z[t]-h);high[i]+=Math.Max(0L,z[t]-h);
                }
            }
            // Pair differences remove the unknown common shift from T.
            for(int i=0;i<n;i++) {
                bound[i]=new long[n];
                for(int j=0;j<i;j++) {
                    long tv=0;
                    for(int t=n;t<k;t++) tv+=Math.Abs(y[i][t]-y[j][t]);
                    if((tv&1)!=0) throw new InvalidOperationException("row mass");
                    long span=B*(R+tv/2);
                    bound[i][j]=span-low[i]+high[j];
                    bound[j][i]=span-low[j]+high[i];
                }
            }
        }
        // All choices of the integer rows are valid provided the row sums
        // equal R. This elimination heuristic just makes the tails small.
        public void Reduce(long[][] y) {
            int p=columns.Length-1,k=y.Length;
            long div=columns[p][p];
            if(div<=0) throw new InvalidOperationException("pivot");
            for(int i=0;i<p;i++) {
                long sum=0;
                for(int j=p;j<k-1;j++) {
                    long v=(j==p ? R : -y[p][j]);
                    long incr=(long)(((BigInteger)columns[p][i]*v)/div);
                    y[i][j]+=incr;
                    sum+=y[i][j];
                }
                y[i][k-1]=R-sum;
            }
        }
        public bool Check(string s,long[] f) {
            int n=s.Length;
            Array.Copy(baseVal,f,n);
            for(int j=0;j<n;j++) if(s[j]=='1') {
                var col=columns[j];
                for(int i=0;i<n;i++) f[i]+=col[i];
            }
            for(int i=0;i<n;i++)
                for(int j=0;j<i;j++) {
                    long gap=f[i]-f[j];
                    if(gap>bound[i][j] || -gap>bound[j][i]) return false;
                }
            return true;
        }
    }
    public static void Run(string line) {
        long[] data=line.Split(' ').Select(long.Parse).ToArray();
        int k=data.Length-1,m=k/2;
        long[] w=data.Skip(1).ToArray();
        long cap=data[0];
        if (k<3 || k%2==0) throw new InvalidOperationException("invalid k");
        for(int i=1;i<k;i++)
            if(2*w[i]>=w[i-1]+w[(i+1)%k])
                throw new InvalidOperationException("not convex");
        long B=w[0]+cap;
        var v=new long[k][]; var y=new long[k][];
        for(int i=0;i<k;i++) {
            v[i]=new long[k]; y[i]=new long[k]; y[i][k-1]=R;
            for(int j=0;j<k;j++) v[i][j]=w[(k+i-j)%k];
        }
        var tests=new Test[k+1];
        for(int n=k-1;n>=1;n--) {
            for(int i=0;i<n;i++)
                if(y[i].Skip(n).Sum()!=R) throw new InvalidOperationException("row normalization");
            tests[n]=new Test(v,y,n,B);
            if(n>1) tests[n].Reduce(y);
        }
        var f=new long[k]; var last=new HashSet<string>{""};
        long total=0, peak=0;
        // Every length-n factor has two overlapping surviving (n-1)-factors.
        for(int n=1;n<=k;n++) {
            var now=new HashSet<string>();
            foreach(var u in last) {
                string suffix=u.Length>0 ? u.Substring(1):"";
                foreach(char bit in "01") {
                    if(n>1 && !last.Contains(suffix+bit)) continue;
                    var s=u+bit;
                    if(n<k && !tests[n].Check(s,f))continue;
                    if(n==k) {
                        if(s.Count(c=>c=='1')!=m) continue;
                        long a=long.MinValue,b=long.MaxValue;
                        for(int i=0;i<k;i++) {
                            long val=0;
                            for(int j=0;j<k;j++) if(s[j]=='1') val+=v[i][j];
                            if(s[i]=='1')a=Math.Max(a,val);
                            else b=Math.Min(b,val);
                        }
                        if(a-b>B)continue;
                    }
                    now.Add(s);
                }
            }
            last=now;total+=last.Count;peak=Math.Max(peak,last.Count);

        }
        // Return every labelled survivor. Python checks counts, rotations
        // and exact scores before grouping into rotation classes.
        Console.WriteLine(k+" "+peak+" "+total+" "+last.Count+" "+String.Join(" ",last));
    }
}
