"""Windows nested job for this Python process and its Lean children only."""
import ctypes as c, sys,os,subprocess
from ctypes import wintypes as w
k=c.WinDLL("kernel32",use_last_error=True)
class Limit(c.Structure):
    _fields_=[("time1",c.c_int64),("time2",c.c_int64),("flags",w.DWORD),
        ("minws",c.c_size_t),("maxws",c.c_size_t),("count",w.DWORD),("affinity",c.c_size_t),
        ("priority",w.DWORD),("scheduling",w.DWORD),("io",c.c_uint64*6),
        ("process",c.c_size_t),("job",c.c_size_t),("peak",c.c_size_t),("peakjob",c.c_size_t)]
def api(name,restype,*args):
    f=getattr(k,name)
    f.restype=restype; f.argtypes=args
    return f
handle=api("CreateJobObjectW",w.HANDLE,c.c_void_p,w.LPCWSTR)(None,None)
if not handle: raise c.WinError(c.get_last_error())
setlimit=api("SetInformationJobObject",w.BOOL,w.HANDLE,c.c_int,c.c_void_p,w.DWORD)
assign=api("AssignProcessToJobObject",w.BOOL,w.HANDLE,w.HANDLE)
query=api("QueryInformationJobObject",w.BOOL,w.HANDLE,c.c_int,c.c_void_p,w.DWORD,c.c_void_p)
params=Limit();params.flags=0x100;params.process=4096*1024**2
if not setlimit(handle,9,c.byref(params),c.sizeof(params)):raise c.WinError(c.get_last_error())
if not assign(handle,w.HANDLE(-1)):raise c.WinError(c.get_last_error())
print("Job limit for private commitment (bytes)", params.process,flush=True)
p=subprocess.run([sys.executable,'-B','-u',*sys.argv[1:]])
if query(handle,9,c.byref(params),c.sizeof(params),None):print("Per-process peak private commitment (bytes)",params.peak,flush=True)
sys.exit(p.returncode)
