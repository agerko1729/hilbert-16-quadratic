import ZephyrWaveSaddle261
import ZephyrWaveMoves261
import AscendDuneBraidLimit261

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
variable (f:Coeff) (b:Grid c) (e:ℝ)
def Spot (u:Base) (x:ℝ):=∃m,Stone f (Stream.Rill.body c u) m x∧c.A≤u.1∧b.Valid (Stream.Rill.body c u)∧Soft (Stream.Rill.body c u) b.T e
def hill:Set Base:={u|∃x,Spot f b e u x}
def Approach (u:Base) (x:ℝ):=∃ᶠz:Base×ℝ in 𝓝 (u,x),Spot f b e z.1 z.2
def cap:=b.B*b.ceiling^(1/c.k)
variable {f b e}
theorem capped (h:u∈hill f b e):u∈Icc (c.A,0,-(1+b.ceiling)*cap b) (b.ceiling,cap b,0):=by
  obtain ⟨x,m,w,hl,hv,he⟩:=h
  let p:=Stream.Rill.body c u
  have k:Peak p:=w.peak
  have hu:p.A≤b.ceiling:=b.bound k rfl rfl w.hit w.flat.le hv
  have hk:0<p.k:=sub_pos.mpr k.right
  have hx:Slope.dry p≤b.ceiling:=by
    unfold Slope.dry Params.k;linarith only [k.left,hu,mul_pos k.left k.pos]
  have hh:0≤(p.A-1)*p.k*p.θ/p.q:=(div_pos (mul_pos (mul_pos (sub_pos.mpr k.over_one) hk) k.angle) k.left).le
  have ha:Stream.Rill.total p≤Slope.cost₀ p:=le_add_of_nonneg_right hh
  have hc:Stream.Rill.total p≤cap b:=ha.trans (hv.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow k.tall.le hx (one_div_nonneg.mpr hk.le)) b.bpos.le))
  have hp:p.α≤cap b:=(le_add_of_nonneg_right k.outer.le).trans hc
  have hH:Stream.Rill.H p= -((1+p.A)*p.α):=by
    have ht:1+p.A≠0:=(add_pos zero_lt_one k.pos).ne'
    unfold Stream.Rill.H Params.α;field_simp
  have hK:0≤Stream.Rill.total p:=(add_pos k.inner k.outer).le
  have h₀:Stream.Rill.H p≤0:=by rw [hH];exact neg_nonpos.mpr (mul_nonneg (add_pos zero_lt_one k.pos).le k.inner.le)
  have h₁:-(1+b.ceiling)*cap b≤Stream.Rill.H p:=by
    rw [hH,neg_mul,neg_le_neg_iff]
    exact mul_le_mul (by linarith only [hu]) hp k.inner.le (by linarith only [k.pos,hu])
  rw [b_val k.toSun] at hc hK
  rw [h_val k.toSun] at h₀ h₁
  exact ⟨⟨hl,hK,h₁⟩,hu,hc,h₀⟩
theorem highest (h:(hill f b e).Nonempty):∃u∈closure (hill f b e),c.A≤u.1∧∀v∈hill f b e,v.1≤u.1:=by
  have hh:closure (hill f b e)⊆Icc (c.A,0,-(1+b.ceiling)*cap b) (b.ceiling,cap b,0):=
    closure_minimal (fun _ hz=>capped hz) isClosed_Icc
  obtain ⟨u,hu,hM⟩:=(isCompact_Icc.of_isClosed_subset isClosed_closure hh).exists_isMaxOn h.closure continuous_fst.continuousOn
  exact ⟨u,hu,(hh hu).1.1,fun v hv=>hM (subset_closure hv)⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
