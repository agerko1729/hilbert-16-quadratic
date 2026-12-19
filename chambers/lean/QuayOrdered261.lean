import QuayStop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
namespace Strong
variable (h:Peak v a) (ha:0<(decode v).α)
include h ha
theorem isolated (hx:Hit a v x):∀ᶠ t in 𝓝[≠] x,D a (t,v)≠0:=
  Ascend.isolated (h.good hx) (h.tr_neg ha).ne hx.ray.pos
    (disk_return hx.periodic hx.surrounds hx.zero (horiz _) hx.ray.pos hx.launch_mem)
theorem left (hx:Inner a v x):∀ᶠ t in 𝓝[<] x,D a (t,v)<0:=by
  filter_upwards [(isolated h ha hx.1.1).filter_mono (nhdsLT_le_nhdsNE _),Ioo_mem_nhdsLT hx.1.1.ray.pos] with t ht hy
  exact (hx.2 _ hy.1 hy.2).lt_of_ne ht
omit ha
theorem branch_reg : AnalyticAt ℝ (a ∘ g v) 0 := by
  have hh : AnalyticAt ℝ a (g v 0):=by rw [g₀];exact h.smooth
  exact hh.comp (g_smooth v).contDiffAt.analyticAt
theorem ray_neutral (u : Critical a v x) : Restoration.slice (ray (decode v) (a ∘ g v)) 0 x=0 ∧
    deriv (Restoration.slice (ray (decode v) (a ∘ g v)) 0) x=0 :=by
  rw [←Sct.Jump.view_eq,Sct.Jump.slice_eq,←dr_eq (h.at_hit u.1).differentiableAt]
  exact ⟨sub_eq_zero.mpr u.1.fix,u.2⟩
include ha
theorem response (u : Critical a v x) : 0<col (D a) B (x,v) ∧
    (iteratedDeriv 2 (Confinement.delta (decode v).field (a v)) x=0 →
    Q (D a) (x,v) Sct.Jump.rad (Sct.Jump.Y v)<Sct.Jump.score a v x*Q (D a) (x,v) Sct.Jump.rad B) :=by
  have hu:=h.at_hit u.1
  have hs : Ascend.SinkMode (decode v):=.inr ⟨h.sound.pos,h.index.low,h.sound.dn,h.index.theta.le,ha⟩
  have h₀ : (a ∘ g v) 0=a v:=by simp
  obtain ⟨hm,ht⟩:=hs.derivatives (branch_reg h) (by rw [h₀];exact h.height)
    (by rw [h₀];exact ⟨h.good u.1,h.tr_neg ha⟩) (by rw [h₀];exact u.1.ray) (ray_neutral h u).1 (ray_neutral h u).2
  rw [←Sct.Jump.view_eq,(Sct.Jump.cols hu.differentiableAt).2] at hm
  refine ⟨hm,fun hz=>?_⟩
  rw [←Sct.Jump.view_eq,Sct.Jump.slice_eq] at ht
  have hd:=ht hz
  have hc : ContinuousAt (fun s:ℝ=>(s,v)) x:=by fun_prop
  have he : ratio (D a ∘ Sct.Jump.view v) =ᶠ[𝓝 x] Sct.Jump.score a v:=by
    filter_upwards [hc.eventually hu.eventually_analyticAt] with s hh
    exact Sct.Jump.ratio_eq hh.differentiableAt
  have hr (b : Node) : HasDerivAt (fun s=>col (D a) b (s,v)) (Q (D a) (x,v) Sct.Jump.rad b) x:=
    col_D hu ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v)) rfl
  rw [he.deriv_eq] at hd
  unfold Sct.Jump.score at hd ⊢
  rw [((hr (Sct.Jump.Y v)).fun_div (hr B) hm.ne').deriv] at hd
  rw [div_mul_eq_mul_div,lt_div_iff₀ hm]
  rw [div_lt_iff₀ (sq_pos_of_pos hm),zero_mul,sub_neg] at hd
  exact hd

theorem order (u : Critical a v x) (w : Critical a v y) (hl : x<y) : Sct.Jump.score a v y<Sct.Jump.score a v x:=by
  have hs : Ascend.SinkMode (decode v):=.inr ⟨h.sound.pos,h.index.low,h.sound.dn,h.index.theta.le,ha⟩
  have h₀ : (a ∘ g v) 0=a v:=by simp
  have ht:=hs.order (branch_reg h) (by rw [h₀];exact h.height)
    (by rw [h₀];exact ⟨h.good u.1,h.tr_neg ha⟩) (by rw [h₀];exact u.1.ray) (by rw [h₀];exact w.1.ray)
    (ray_neutral h u).1 (ray_neutral h u).2 (ray_neutral h w).1 (ray_neutral h w).2 hl
  rwa [←Sct.Jump.view_eq,Sct.Jump.ratio_eq (h.at_hit u.1).differentiableAt,Sct.Jump.ratio_eq (h.at_hit w.1).differentiableAt] at ht

end Strong
end Chambers.Quay
