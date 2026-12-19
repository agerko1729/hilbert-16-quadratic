import LagoonEdges261

/-! Closing a secant fiber while retaining both the roots and the
    saddle data. This avoids divisions at potentially colliding roots. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
abbrev Tank:=Sheet × Plane
namespace Tank
variable (X:Tank) (b:Bool) (c:Sec)
def sheet:=X.1
def z:=X.2.1
def d:=X.2.2
def r:=if b then X.sheet.v else X.sheet.u
def i:=if b then X.sheet.u else X.sheet.v
def w:=X.sheet.w
def arm:=X.sheet.arm (X.r b)
def L:=(X.d*X.z-c.κ)/c.P
def A:=1+2*X.z^2-X.d*X.z-X.L c
def B:= -X.z^2+X.d*X.z-c.q*X.L c
def C:=X.z*(X.A c-1+c.q*X.L c)
def ell:=SecWeak.ell (X.A c) (X.B c) (X.C c+X.d) X.d
def chosen:=X.sheet.Site (X.r b) (X.i b)
structure Lock:Prop where
  fiber:c.Fiber (X.arm b)
  z:(X.arm b).α=X.z
  d:(X.arm b).d=X.d
structure Sail:Prop extends X.Lock b c where
  site:X.chosen b
  d0:0≤X.d

@[fun_prop] theorem csh:Continuous sheet:=continuous_fst
@[fun_prop] theorem cz:Continuous z:=by unfold z;fun_prop
@[fun_prop] theorem cd:Continuous d:=by unfold d;fun_prop
@[fun_prop] theorem cr:Continuous (fun X:Tank=>X.r b):=by cases b <;>simp [r]<;>fun_prop
@[fun_prop] theorem ci:Continuous (fun X:Tank=>X.i b):=by cases b <;>simp [i]<;>fun_prop
@[fun_prop] theorem cw:Continuous w:=by unfold w;fun_prop
@[fun_prop] theorem cl:Continuous (fun X:Tank=>X.L c):=by unfold L;fun_prop
@[fun_prop] theorem ca:Continuous (fun X:Tank=>X.A c):=by unfold A;fun_prop
@[fun_prop] theorem cb:Continuous (fun X:Tank=>X.B c):=by unfold B;fun_prop
@[fun_prop] theorem cc:Continuous (fun X:Tank=>X.C c):=by unfold C;fun_prop
@[fun_prop] theorem ce:Continuous (fun X:Tank=>X.ell c):=by unfold ell SecWeak.ell;fun_prop
theorem carm:Continuous (fun X:Tank=>X.arm b):=by unfold arm Sheet.arm Sheet.ω;fun_prop
theorem signs:X.chosen b ↔ X.sheet.Valid ∧ X.sheet.Inner ∧ 0<(X.r b-X.i b)*X.sheet.σ 0:=by
  constructor
  · rintro ⟨h,hp,(⟨ha,hc,hs⟩|⟨ha,hc,hs⟩)⟩ <;>refine ⟨h,hp,?_⟩ <;>rw [ha,hc]
    · exact mul_pos (sub_pos.mpr h.sorted.1) hs
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.sorted.1) hs
  rintro ⟨h,hp,hs⟩
  refine ⟨h,hp,?_⟩
  cases b
  · exact .inr ⟨rfl,rfl,neg_of_mul_pos_right hs (sub_nonpos.mpr h.sorted.1.le)⟩
  exact .inl ⟨rfl,rfl,pos_of_mul_pos_right hs (sub_nonneg.mpr h.sorted.1.le)⟩
variable {X b c}
theorem chosen.near (h:X.chosen b):∀ᶠ Y in 𝓝 X,Y.chosen b:=by
  obtain ⟨hv,hi,hs⟩:=(X.signs b).mp h
  have hc:Continuous (fun X:Tank=>(X.r b-X.i b)*X.sheet.σ 0):=by unfold Sheet.σ;fun_prop
  filter_upwards [(csh.tendsto X).eventually (Sheet.valid_near hv),(csh.tendsto X).eventually hi.near,
    hc.continuousAt.eventually_const_lt hs] with Y hv hi hs
  exact (Y.signs b).mpr ⟨hv,hi,hs⟩
theorem Lock.P (h:X.Lock b c):(X.arm b).P=c.P:=by unfold Sec.P;rw [h.fiber.1]
theorem Lock.L (h:X.Lock b c) (hp:c.P≠0):(X.arm b).idx=X.L c:=by
  rw [Tank.L,←h.d,←h.z,←h.fiber.2.1,Sec.key,h.P];field_simp;ring
theorem Lock.A (h:X.Lock b c) (hp:c.P≠0):(X.arm b).A=X.A c:=by rw [Sec.A,h.d,h.z,h.L hp];rfl
theorem Lock.ell (h:X.Lock b c) (hp:c.P≠0):(X.arm b).model.first=X.ell c:=by
  change SecWeak.ell _ _ _ _=_
  simp only [Sec.model,Base.a,Base.b,Base.h,Base.d,Sec.C,Sec.B,h.A hp,h.d,h.z,h.fiber.1,h.L hp]
  rfl
theorem Sail.q (h:X.Sail b c):X.sheet.q=c.q:=h.fiber.1
theorem Sail.lead (h:X.Sail b c):0<c.P:=h.toLock.P ▸ h.site.good.leading
theorem Sail.live (h:X.Sail b c):(X.arm b).Live:=h.site.live
theorem Sail.knot (h:X.Sail b c):0≤X.sheet.atTrace (X.r b) 0:=by
  have hd:0≤(X.sheet.arm (X.r b)).d:=h.d.symm ▸ h.d0
  rw [←h.site.active];exact mul_nonneg (mul_nonneg hd h.site.good.frequency.le) h.site.rates.1.le
end Tank
end Lagoon
end Chambers.Sct.Inlet
