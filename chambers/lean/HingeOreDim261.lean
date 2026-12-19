import HingeOreDark261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)

theorem F_comp {X:Type*} [TopologicalSpace X] {a b c d:X→ℝ}
    (ha:Continuous a) (hb:Continuous b) (hc:Continuous c) (hd:Continuous d):
    Continuous (fun x=>F (a x) (b x) (c x) (d x)):=by
  apply continuous_pi
  intro i;fin_cases i <;>simp [F] <;>fun_prop
theorem pinned (A B D W:ℝ):Pinned (F A B D W):=⟨(axis ..).zero,(axis ..).2.1⟩
theorem dim (h:Weak (F A B D W)) (ht:first A B D W≤0):Reached (F A B D W):=by
  apply h.active.approach
  let f:=fun x:ℝ=>F A B x W
  have hc:Continuous f:=F_comp continuous_const continuous_const continuous_id continuous_const
  have hj:Tendsto f (𝓝[<] D) (𝓝 (F A B D W)):=(hc.tendsto D).mono_left nhdsWithin_le_nhds
  apply hj.frequently
  apply Eventually.frequently
  filter_upwards [hj.eventually h.near,self_mem_nhdsWithin] with x hx hy
  have hk:=hx (pinned ..) (flat ..)
  have he:=land.mp hk.1
  have hl:first A B x W<0:=by
    unfold first at ht ⊢
    linarith only [ht,mul_lt_mul_of_pos_right (show x<D from hy) he.wide]
  exact ⟨hk.active,dark_proved _ _ _ _ he hl⟩
def Glow:Prop:=∀A B D W,Weak (F A B D W)→0<first A B D W→Reached (F A B D W)
theorem close (h:Glow):Last.tally 2 1 3≤3:=by
  apply weak_suffices
  apply solves
  intro A B D W ho hi
  have hh:Weak (F A B D W):=⟨land.mpr ho,flat ..,hi⟩
  exact (le_or_gt (first A B D W) 0).elim (dim hh) (h _ _ _ _ hh)

end Ore

end Chambers.Hinge
