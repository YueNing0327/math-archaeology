# 第二辑的一个核验选项勘误

第二辑「隐藏状态有限窗」附带的 returns/verify.py 旧版接受 --compare 参数，却没有执行与指定旧回执的比较。原来的逐模块编译、公理和引用检查、leanchecker 重放均有执行；**不能据此说指定的两份回执已由旧命令比成相同**。该问题不改变数学证明。

[更正脚本](verify.py)保留在本目录；第一、二辑的历史核验记录未改。要复验旧结果，可将脚本另存为[第二辑](../../02/returns/README.md)目录的 returns/verify_checked.py，再在该 returns/ 内运行：

~~~text
python -I -B verify_checked.py --project PATH_TO_LEAN --compare verification.json
~~~

[比较分支测试记录](comparison.json)使用该目录的真实旧回执作为固定返回值，检查命令行的比较逻辑。原样和改字典键序通过；删项、增项、改类型、改嵌套记录等九种差异均遭拒绝。这个测试没有重新编译第二辑的旧模块。
