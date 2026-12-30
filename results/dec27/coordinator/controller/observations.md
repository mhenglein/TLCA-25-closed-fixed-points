# Recorded observations

Historical outputs for coordinator/controller. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## probe-first.log

````text
frame e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
ok shortlex 0..8
ok unpack complete and six failures
ok zero pass
ok zero mismatch
ok shape before scope
ok no newly enabled mark
ok inner only
ok inner only result
ok lift below binder
ok lower above binder
ok two nested marks
ok one total step insufficient
ok split total two
ok gap via lower bound
ok malformed first
ok p>8 cost zero
ok out binds outer x
````

<a id="out-2"></a>
## probe-limit.log

````text
frame e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
ok shortlex 0..8
ok unpack complete and six failures
ok zero pass
ok zero mismatch
ok shape before scope
ok no newly enabled mark
ok inner only
ok inner only result
ok lift below binder
ok lower above binder
ok two nested marks
ok one total step insufficient
ok split total two
ok gap via lower bound
ok malformed first
ok p>8 cost zero
ok out binds outer x
ok p>8 nontrivial length
ok p=8 bill
Traceback (most recent call last):
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 26, in wh
    return op(arg) if callable(op) else (op,arg)
           ^^^^^^^
  File "swarm/C0/controller/probe.py", line 24, in <lambda>
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
                                   ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 23, in wh
    if type(t)==int:return e[t].force()
                           ^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 20, in force
    self.val=wh(self.t,self.e);self.t=self.e=None
             ^^^^^^^^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
  File "swarm/C0/controller/probe.py", line 25, in wh
    op=wh(t[0],e);arg=Lazy(t[1],e)
       ^^^^^^^^^^
RecursionError: maximum recursion depth exceeded
````

<a id="out-3"></a>
## probe.log

````text
frame e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
ok shortlex 0..8
ok unpack complete and six failures
ok zero pass
ok zero mismatch
ok shape before scope
ok no newly enabled mark
ok inner only
ok inner only result
ok lift below binder
ok lower above binder
ok two nested marks
ok one total step insufficient
ok split total two
ok gap via lower bound
ok malformed first
ok p>8 cost zero
ok out binds outer x
ok p>8 nontrivial length
ok p=8 bill
ok quote binder/app/variable
ok quote open index
ok ctrl tiny
ok front tiny vs named
ok back tiny vs named
ok frame slots
ok protected old
ok decoder with second projection
ok half
ok default with second projection
ok send mock field front
ok send mock field back
ok send equality gate
ok key all differ
ok key last match
U 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 4789512
W 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 4789512
ok p9 local exact seek
ok p9 local gap
ok hit price bound
ok zero key index
ok zero index kernel tiny k
````
