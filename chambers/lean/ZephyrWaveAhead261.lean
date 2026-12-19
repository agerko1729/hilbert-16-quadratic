import ZephyrWaveLight261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Dike (Grid)
variable {b:Grid c} {z:Base}
def Ahead (b:Grid c) (e:ℝ) (u v:Base):=u.1<v.1 ∧ Solid (Stream.Rill.body c v) b.T e ∧ b.Strict (Stream.Rill.body c v)
theorem Ahead.near (h:Ahead b e u z) (k:Peak (Stream.Rill.body c z)):∀ᶠv in 𝓝 z,Ahead b e u v:=by
  have hg:=h.2.2
  rw [b.strict_eq (d:=Stream.Rill.body c z) rfl rfl,read_body k.toSun] at hg
  have hc (l:ℝ):ContinuousAt (b.fee l) z:=by simpa only [read_body k.toSun] using (b.reg k rfl l).continuousAt
  have hh:∀ᶠv in 𝓝 z,∀y∈Icc (-1:ℝ) 0,0<value c b.T e (v,y):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hv:0<value c b.T e (z,y):=by rw [wall_eq k.toSun];exact h.2.1 y hy
    exact ((smooth_val c b.T e).continuousAt (x:=(z,y))).eventually_const_lt hv
  have h₀:0<z.1:=k.pos
  filter_upwards [hh,continuousAt_fst.eventually_const_lt h.1,continuousAt_fst.eventually_const_lt h₀,
    (hc 0).eventually_lt_const hg.1,(hc b.τ).eventually_lt_const hg.2] with v h₁ h₂ h₃ h₄ h₅
  have w:=sun b.orig.toSun h₃
  refine ⟨h₂,fun y hy=>(wall_eq w).symm.trans_gt (h₁ _ hy),?_⟩
  rw [b.strict_eq (d:=Stream.Rill.body c v) rfl rfl,read_body w]
  exact ⟨h₄,h₅⟩
theorem ahead {F:Base×ℝ→Base} (w:Peak (Stream.Rill.body c u)) (h:Approach f b e u x) (he:0≤e)
    (hs:Cuts b (Stream.Rill.body c u) d) (hg:Raises (Stream.Rill.body c u) b.T e d) (hp:0<d.1)
    (hF:ContDiffAt ℝ 1 F (u,0)) (h₀:F (u,0)=u) (hD:HasDerivAt (fun t=>F (u,t)) d 0):
    ∀ᶠt in 𝓝[>] (0:ℝ),Ahead b e u (F (u,t)):=by
  have hv:=h.valid w
  have hi:=h.soft w.toSun
  let v:=fun t=>F (u,t)
  let r:=fun t:ℝ=>t⁻¹ • (v t-u)
  have hr:Tendsto r (𝓝[>] 0) (𝓝 d):=by simpa only [zero_add,h₀] using hD.tendsto_slope_zero_right
  have ht:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have hK:=b.protects w rfl rfl hv hs hF (h₀.trans (read_body w.toSun).symm) hD
  have hW:=moves b.orig.toSun w.toSun hi hg he hp
  filter_upwards [(tendsto_const_nhds.prodMk_nhds ht).eventually hK,
    ((tendsto_const_nhds.prodMk_nhds hr).prodMk_nhds ht).eventually hW,
    hr.eventually (continuousAt_fst.eventually_const_lt hp),eventually_mem_nhdsWithin] with t h₁ h₂ h₃ h₄
  have eq:u+t • r t=F (u,t):=by simp [r,v,smul_smul,(show 0<t from h₄).ne']
  rw [h₀] at h₁
  refine ⟨?_,?_,h₁ h₄ hv⟩
  · rw [←eq];exact lt_add_of_pos_right _ (mul_pos h₄ h₃)
  rw [←eq];exact h₂ h₄ hi
theorem zero_pay (a:Scene p m) (w:Sun p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0) (s:ℝ):
    fderiv ℝ a.gap (pt p x) (crosswind p (go a x s),0)=0:=by
  have he:(crosswind p (go a x s),(0:ℝ))= -(crosswind p (Stream.Rill.wind p s (-pay a x s)),0):=by
    unfold go Dike.flow crosswind;ext <;> dsimp <;> ring
  rw [he,map_neg,Slope.Ridge.pays a hx w hd,sub_self,zero_mul,neg_zero]
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
