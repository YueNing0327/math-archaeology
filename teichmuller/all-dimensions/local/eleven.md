# 十一维：合并同一条线的两个端点再拆分

**研究手稿，未经过同行评审或形式化验证。** 与[十二维档](twelve.md)合用，对[原问题](README.md)得到
```math
 \boxed{p_n=R_n\quad(n\ge11),\qquad
 \min\{6.08,R_n\}\le p_n\le R_n\quad(n\ge3).}
```
特别地 $`6.060166483354\lt p_{11}\lt6.060166483356`$，固定 $`p=6.08`$ 时第一次存在某张严格正系数表让所有轴平行盒都输的维数为 11。

## 1. 物理支付倍数可以加 2

[原来的两层拆线](../../limit-closure/alternate.md)对非初始纵线 $`I`$ 写
```math
 l=|I|,\qquad g=\mathrm{ess\,sup} I-l,\qquad
 v=\delta(I)/(2c)\le l/2,\qquad f=l-v,\qquad A_0=2c/d .
```
有 $`g\ge A_0v`$。固定其余坐标 $`y`$，简写 $`w(x)=w(x,y)`$，它在非负轴上凸且不减。最远正端点付 $`w(l+g)`$。每个空隙的右端也是正端点，故由单调性和三角不等式，其余正端点合计至少付 $`w(g)`$。两项不要立刻分派：先置 $`A=A_0+2`$，则
```math
 \max\{f,Av\}\le l+g,\qquad
 f+Av=l+(A_0+1)v\le l+2g
```
（用 $`A_0\ge1`$）。由二元凸性，
```math
 \boxed{\quad w(l+g)+w(g)\ge w(f)+w(Av).\quad}\qquad (1)
```
确切地说，若目标中较小的坐标不超过 $`g`$，逐项比较；否则两坐标都在 $`[g,l+g]`$ 内，用两端弦作上界，系数和由总长条件控制。初始线仍只取一份 $`w(f)`$。

因此第二层可以分得 $`\alpha w(Av)+(1-\alpha)w(0)`$，在[换尺度](fifteen.md)的辅助行取 $`\Lambda=\eta A`$、辅助高 $`v/\eta`$。这是利用原来第一层没有索取的端点余量，**实际错位费与原图交叠仍按 $`A_0`$ 计算**。

## 2. 合到两层预算

取 $`n=11,p=R_{11}`$ 和 $`n=10,p=6.08`$，均在 $`[6.06,6.08]`$。用
```math
 c=\log2,\quad d=1/6,\quad M=.377,\quad F=1+M,\quad
 \alpha=.57,\quad\eta=.845 .
```

* [法向与环](eleven-normal.md)处理 $`p\gt6`$ 的接触定位、负价与导数，提供 $`k=1,\lambda=5.3`$ 的曲率界。[补偿引理](compensated.md)给出压底亏损至多 $`1.17V_2`$。因 (1)，[小高度段](eleven-small.md)的两个前提均满足。该段按 $`1.20V_2`$ 预留，覆盖 $`z\le2.1`$。
* **对 $`p\ge6`$ 扩展第二层熵常数。** [第二层核](lower-second.md)满足
  ```math
  \frac{m_p(u)}{p-1}=(1-u)\int_{1-u}^1 t^{p-1}\,dt ,
  ```
  故同一族行上 $`T_{2,p}\le(p-1)T_{2,6}/5`$。由该文 $`P=6`$ 的严格界，$`.775284724\cdot5.08/5\lt.79`$，可取 $`C=.79`$。坏行子集的归一化也是同一估计。因此 [twelve.md 式 (1)](twelve.md) 仍对 $`b\ge1/4`$ 成立。
* **大高度。** 在 [twelve.md §3](twelve.md) 取 $`A_{\mathrm{pay}}=A`$，保持 $`C_b`$ 中的 $`A_0=12c`$。有 $`8.7\lt\Lambda\lt8.8`$。当 $`2.1\le z\le32`$ 时 $`2^{-14}\lt x=(\Lambda/z)^p\lt2^{15}`$，用相邻二次幂分片，截 $`1/z`$ 的上界至 $`1/2.1`$，照该文验两个区间的上包络。$`z\ge32`$ 时仍有 $`x\lt1/32,\ \tau\lt10^{-6},\ .82\lt\gamma\lt.836`$。用 $`A\lt10.4`$ 得 $`a\gt.94,\ N\gt.75`$，故同文无穷端的五个比较仍成立，特别是 $`F\eta\gamma\lt.999\cdot.99`$。

这就对所有 $`z\gt0`$ 得到平片不等式。按[十二维档 §4](twelve.md)先取投影界、再作真实行及固定面合并、环求和与面片归约。最后结合[矩形反例](../../high-limit/rect-limit.md)和[单调性](../../high-limit/threshold.md)得到结论。

[法向证书](verify_eleven_normal.py)、[小段证书](verify_eleven_small.py)、[补偿及大段证书](verify_eleven.py)均只用标准库。大段默认 560 盒、两次加密 2240 盒，对应标量共同认证余量分别 $`\ge1.49\cdot10^{-9}`$、$`\ge9.39516\cdot10^{-7}`$。脚本不代替几何证明。
