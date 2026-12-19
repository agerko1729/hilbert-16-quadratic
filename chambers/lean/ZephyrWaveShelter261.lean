import ZephyrWaveShore261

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
theorem Shore.left_zero {v:ℝ} (h : Shore p) (hc : p.C<0) (hv : 1≤v) (hr : p.R (-v)=0) :
    0<slope p (-v) := by
  have hu := lt_of_le_of_ne hv (fun e => h.R_one.ne' (e.symm ▸ hr))
  have hw := zero_lt_one.trans hu
  have he : (v-1)*(-(2+v)*slope p (-1)-v*(1+2*v)*slope p (-v)) =
      ((2+v)+v*(1+2*v))*(p.R (-v)-p.R (-1))+(v-1)^3*(2*(1+v)*p.C-Confinement.c₁ p/v) := by
    rw [p.R_expand (neg_ne_zero.mpr hw.ne'),p.R_expand (by norm_num : (-1:ℝ)≠0)]
    unfold Confinement.slope Confinement.c₁ Confinement.c₂
    field_simp;ring
  have hm : 2*(1+v)*p.C-Confinement.c₁ p/v<0 := sub_neg.mpr
    ((mul_neg_of_pos_of_neg (by positivity) hc).trans (div_pos h.leg hw))
  have hn : (v-1)*(-(2+v)*slope p (-1)-v*(1+2*v)*slope p (-v))<0 := by
    rw [he,hr,zero_sub]
    exact add_neg (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos h.R_one))
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hu) _) hm)
  have hx := neg_of_mul_neg_right hn (sub_nonneg.mpr hv)
  exact pos_of_mul_pos_right ((mul_pos_of_neg_of_neg (by linarith) h.start).trans (sub_neg.mp hx)) (by positivity)

theorem slope_neg (w:Sun p) (h:Shore p) (hy:0<y):slope p y<0:=by
  have hu:=h.leg
  have hd:=w.left
  have ht:=(by have:=w.left;unfold Params.t;positivity : 0<p.t)
  have ha:=h.pos
  have hv:0<Confinement.c₂ p:=by unfold Confinement.c₂;positivity
  unfold Confinement.slope
  linarith only [h.coefficient,mul_neg_of_neg_of_pos w.down hy,show 0<Confinement.c₁ p/y^2 by positivity,
    show 0<2*Confinement.c₂ p/y^3 by positivity]
theorem positive (w:Sun p) (h:Shore p) (hy:0<m.2) (he:p.field.eval m=0):0<p.field.det m:=by
  rw [(station w he).2.2.2.1]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (slope_neg w h hy)
theorem good (w:Sun p) (h:Shore p) (hg:Stream.Exit p):Good p:=by
  refine ⟨w,?_,h.angle.trans h.back,w.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,_,hu,hv,_⟩:=station w ((evalu ..).trans he)
  rcases hn.lt_or_gt with hy|hy
  · have hh:m.2< -1:=lt_of_not_ge fun k=>(hg _ k hy).ne' hu
    rw [hv];apply mul_pos (neg_pos.mpr hy)
    simpa using h.left_zero w.down (v:= -m.2) (by linarith only [hh]) (by simpa using hu)
  exact positive w h hy ((evalu ..).trans he)
theorem back (w:Sun c) (h:Shore c) (hα:0≤c.α) : Bautin.Sky.Mismatch c.flipped := by
  apply Basin.Vale.mismatch w.flip.pos w.left w.right
  intro y hy
  obtain ⟨ha,hb⟩:=c.flipped_residues h.pos
  unfold Positive.correction
  rw [ha,hb]
  change -c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y)<0
  have ht:=h.angle
  have hv:=h.pos
  apply neg_of_mul_neg_right (a:=c.A^2) _ (sq_nonneg _)
  have he:c.A^2*(-c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y))=
    -c.A^2*c.θ*y*(1+y)-c.A*(c.α+c.β-c.θ)*(1+y)+c.α*(1+c.A):=by field_simp;ring
  rw [he]

  have hh:0<c.α+c.β-c.θ:=by linarith only [hα,h.back]
  linarith only [show 0<c.A^2*c.θ*y*(1+y) by positivity,show 0<c.A*(c.α+c.β-c.θ)*y by positivity,h.top]


end Tidepool

end Zephyr
end Chambers.Ascend.Dune
