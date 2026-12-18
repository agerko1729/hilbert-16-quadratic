import SctJumpPivot261
import AscendMotion261

/-! The two ordered displacement derivatives
    remain transverse in the full chart, including
    the exceptional values of the leading data. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement One.Stable Restoration Ascend.Motion
open ChamberSourceVariation (ray)
variable {a : Site→Plane} {v : Site} {x y : ℝ}
abbrev Node:=ℝ × Site
def rad : Node:=(1,0)
def Y (v : Site) : Node:=(0,0,(Ascend.Y (decode v)).2)
def B : Node:=(0,0,0,0,1)
def g (v : Site) (u : Plane) := recode (ChamberSourceVariation.affine (decode v) u)
def view (v : Site) (u : ℝ × Plane):=(u.1,g v u.2)
theorem g_smooth (v : Site) : ContDiff ℝ ω (g v):=by unfold g ChamberSourceVariation.affine recode;fun_prop
@[simp] theorem g₀ (v : Site) : g v 0=v:=by simp [g]
theorem view_eq (a : Site→Plane) (v : Site) : D a ∘ view v=ray (decode v) (a ∘ g v):=rfl
theorem slice_eq (a : Site→Plane) (v : Site) : Restoration.slice (D a ∘ view v) 0=Confinement.delta (decode v).field (a v):=by
  funext s;simp only [Restoration.slice,comp_apply,view,g₀,D]

theorem col_view (h : DifferentiableAt ℝ (D a) (x,v)) (u : Plane) :
    fderiv ℝ (D a ∘ view v) (x,0) (0,u)=col (D a) (u.1 • Y v + u.2 • B) (x,v):=by
  let z:=(x,v)
  let w:=u.1 • Y v + u.2 • B
  let l (t : ℝ):=(x,t • u)
  have hv : HasDerivAt l (0,u) 0:=by
    have ht : HasDerivAt (fun t:ℝ=>t • u) u 0:=by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
    exact (hasDerivAt_const 0 x).prodMk ht
  have he : view v ∘ l=(fun t=>z+t • w):=by
    funext t
    ext <;>simp [view,g,ChamberSourceVariation.affine,recode,l,z,w,Y,B,Ascend.Y,decode] <;>ring
  have hd : HasDerivAt (view v ∘ l) w 0:=by
    rw [he];simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have h₀ : DifferentiableAt ℝ (D a) (view v (x,0)):=by simpa [view]
  have ht : DifferentiableAt ℝ (view v) (x,0):=by
    have hl:=(g_smooth v).differentiable (by simp)
    unfold view;fun_prop
  exact ((h₀.comp (x,0) ht).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp [l])).unique
    (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [view,l]))
theorem cols (h : DifferentiableAt ℝ (D a) (x,v)) :
    Da (D a ∘ view v) x = col (D a) (Y v) (x,v) ∧ Db (D a ∘ view v) x = col (D a) B (x,v):=
  ⟨by simpa [Da] using col_view h (1,0),by simpa [Db] using col_view h (0,1)⟩

def score (a : Site→Plane) (v : Site) (x : ℝ) := col (D a) (Y v) (x,v)/col (D a) B (x,v)
theorem ratio_eq (h : DifferentiableAt ℝ (D a) (x,v)) : ratio (D a ∘ view v) x=score a v x:=
  congrArg₂ (· / ·) (cols h).1 (cols h).2

namespace Frame
variable (h : Frame v a) (hp : (decode v).admissible)
include h
theorem branch_reg : AnalyticAt ℝ (a ∘ g v) 0 := by
  have hh : AnalyticAt ℝ a (g v 0):=by rw [g₀];exact h.smooth
  exact hh.comp (g_smooth v).contDiffAt.analyticAt
theorem ray_neutral (u : Unit a v x) : Restoration.slice (ray (decode v) (a ∘ g v)) 0 x=0 ∧
    deriv (Restoration.slice (ray (decode v) (a ∘ g v)) 0) x=0 :=by
  rw [←view_eq,slice_eq,←dr_eq (h.at_hit u.1).differentiableAt]
  exact ⟨sub_eq_zero.mpr u.1.fix,u.2⟩
include hp
theorem response (u : Unit a v x) : 0<col (D a) B (x,v) ∧
    (iteratedDeriv 2 (Confinement.delta (decode v).field (a v)) x=0 →
    Q (D a) (x,v) rad (Y v)<score a v x*Q (D a) (x,v) rad B) :=by
  have hu:=h.at_hit u.1
  have hs : Ascend.SinkMode (decode v):=.inl hp
  have h₀ : (a ∘ g v) 0=a v:=by simp
  obtain ⟨hm,ht⟩:=hs.derivatives h.branch_reg (by rw [h₀];exact h.pos)
    (by rw [h₀];exact ⟨h.good u.1,h.tr_neg⟩) (by rw [h₀];exact u.1.ray) (h.ray_neutral u).1 (h.ray_neutral u).2
  rw [←view_eq,(cols hu.differentiableAt).2] at hm
  refine ⟨hm,fun hz=>?_⟩
  rw [←view_eq,slice_eq] at ht
  have hd:=ht hz
  have hc : ContinuousAt (fun s:ℝ=>(s,v)) x:=by fun_prop
  have he : ratio (D a ∘ view v) =ᶠ[𝓝 x] score a v:=by
    filter_upwards [hc.eventually hu.eventually_analyticAt] with s hh
    exact ratio_eq hh.differentiableAt
  have hr (b : Node) : HasDerivAt (fun s=>col (D a) b (s,v)) (Q (D a) (x,v) rad b) x:=
    col_D hu ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v)) rfl
  rw [he.deriv_eq] at hd
  unfold score at hd ⊢
  rw [((hr (Y v)).fun_div (hr B) hm.ne').deriv] at hd
  rw [div_mul_eq_mul_div,lt_div_iff₀ hm]
  rw [div_lt_iff₀ (sq_pos_of_pos hm),zero_mul,sub_neg] at hd
  exact hd

theorem order (u : Unit a v x) (w : Unit a v y) (hl : x<y) : score a v y<score a v x:=by
  have hs : Ascend.SinkMode (decode v):=.inl hp
  have h₀ : (a ∘ g v) 0=a v:=by simp
  have ht:=hs.order h.branch_reg (by rw [h₀];exact h.pos)
    (by rw [h₀];exact ⟨h.good u.1,h.tr_neg⟩) (by rw [h₀];exact u.1.ray) (by rw [h₀];exact w.1.ray)
    (h.ray_neutral u).1 (h.ray_neutral u).2 (h.ray_neutral w).1 (h.ray_neutral w).2 hl
  rwa [←view_eq,ratio_eq (h.at_hit u.1).differentiableAt,ratio_eq (h.at_hit w.1).differentiableAt] at ht
end Frame
end Chambers.Sct.Jump
