import SurgeRun261
import SurgeBay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
open Wheel.Wash
variable {G:Set Plane}
variable {y s:ℝ} {f:Coeff}
def spot (q C:ℝ) (u:Arc) (y:ℝ):=(size q C u)⁻¹ • Affine.act (turn q C u.2) (peg y)
theorem overlap (hc:Clear q C u):Affine.act (mat q C u) (spot q C u y)=peg y:=by
  unfold spot mat
  have he (s:ℝ) (M:Matrix2) (p:Plane):Affine.act (s • M) p=s • Affine.act M p:=by
    ext <;> simp [Affine.act] <;> ring
  rw [he,act_scale,inv_act _ _ (det_frame.trans_ne hc.nz.ne'),smul_inv_smul₀ hc.height.ne']
theorem first_spot (h:Area q C r):spot q C (r,0) y=peg y:=by
  simp [spot,(start (C:=C) h.T h.zone).2.1,turn,Affine.act]
theorem contSpot (hc:Clear q C u):ContinuousAt (fun v:Arc=>spot q C v y) u:=by
  have ha:=hc.csize.continuousAt
  have hb:=hc.height.ne'
  unfold spot turn Affine.act;fun_prop (disch:=assumption)
def Rail (q C y:ℝ) (r:Slice) (m:Plane) (T:ℝ):=∀t∈Icc 0 T,Safe q C y ((r,m),t)
theorem Rail.beyond (h:Rail q C y r m s) (c:Carries f q C r m) (ht:t∈Ioc 0 s):
    K (move q C (r,t))<(send q C (r,t) m).2:=by
  have hu:=h t (Ioc_subset_Icc_self ht)
  have hs:=sink (f:=size q C) (r:=r) ht.1 (fun v hv=>(h v ⟨hv.1,hv.2.trans ht.2⟩).s)
  have hx:=sink (f:=X q C) (r:=r) ht.1 (fun v hv=>(h v ⟨hv.1,hv.2.trans ht.2⟩).x)
  rw [(start (C:=C) c.area.T c.area.zone).2.1] at hs
  rw [startX] at hx
  exact Sweep.beyond c.area hu.clear hu.draft ht.1 c.beyond.le hs.le hx.le
theorem Rail.bay (h:Rail q C y r m s) (c:Carries f q C r m) (ht:t∈Ioc 0 s)
    (ho:(field (F q C r)).PeriodicOrbit G) (hp:FourCycles.Surrounds G m):
    Bay (field (F q C (move q C (r,t)))) (send q C (r,t) m) (Affine.act (mat q C (r,t)) '' circle m G):=by
  have hu:=h t (Ioc_subset_Icc_self ht)
  have hc:Clear q C (r,t):=hu.clear
  have hv:1<K (move q C (r,t)):=hc.long
  have he:vel (F q C (move q C (r,t))) (send q C (r,t) m)=0:=by
    rw [equation c.area.lo hc,c.loaded.zero,act_zero,smul_zero]
  have hg:send q C (r,t) m∈(field (F q C (move q C (r,t)))).good:=by
    refine ⟨(field_eval ..).trans he,?_⟩
    rw [field_trace,field_det];exact hu.go
  exact Sweep.bay hc c.area.lo ht.1 hu.high (Loaded_good c.loaded) c.loaded.pos ho hp hg
    ((zero_lt_one.trans hv).trans (h.beyond c ht))
end Sweep
end Chambers.Rock.Surge