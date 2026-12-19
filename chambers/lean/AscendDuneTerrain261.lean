import AscendDunePathSlope261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

def ghost (c:Params) (s x:ℝ):Params:={c with C:=C c s x,A:=A c s x}
def P₀ (c:Params) (s x:ℝ):=P (ghost c s x) x
def score₀ (p:Params) (x:ℝ):=W₁ p*P p x-p.k*(1+p.A)^2*p.θ
theorem angle_shift (c:Params) (s x:ℝ):(ghost c s x).θ=C c s x-c.C+c.θ:=by
  unfold ghost Params.θ Params.k;dsimp;ring
theorem ghost_peak (c:Params) (s x:ℝ) (hy:0<x):Rock.K (ghost c s x) x=0:=by
  rw [critical hy]
  exact sub_self _
theorem score_peak (h:Sun c) (hx:0<x) (hy:x<c.A) (hh:Rock.K c x=0) (hw:0<W₁ c):
    0<score₀ c x:=by
  have hz:=decrease h hx hy
  rw [center h,hh,mul_zero] at hz
  have hu:=upper_bound h hx hh.ge h.pos
  rw [hh,mul_zero,add_zero] at hu
  have hp:=derivative_id (x:=0) h h.pos.ne' (sub_self _).symm
  rw [rise h h.pos.ne'] at hp
  have hb:0<score₀ c c.A:=by
    apply pos_of_mul_pos_right (a:=c.A^3) _ (pow_nonneg h.pos.le _)
    have ha:=h.pos
    unfold score₀ gauge W₁ at *
    linarith only [hp,mul_neg_of_neg_of_pos hz (show 0<c.A^2*(c.A+1) by positivity)]
  unfold score₀ at *
  linarith only [hb,mul_le_mul_of_nonneg_left hu hw.le]

namespace Initial
include h
theorem ghost_sun (hx:x∈Ioc 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C) : Sun (ghost c s x):=by
  let d:=ghost c s x
  have hd:0<d.q:=h.left
  have hk:0<d.k:=h.toSun.k_pos
  have ha:0<d.A:=hx.1.trans_le (h.rangeA hx).1
  have hh:0≤d.θ:=by unfold d;rw [angle_shift];linarith only [ht.1]
  have hc:1+4*d.k*d.C=4*d.k*d.θ+1/(1+2*d.q)^2:=by unfold Params.θ;field_simp;ring
  exact ⟨ha,hd,h.right,ht.2.trans_lt h.down,by rw [hc];positivity⟩

set_option maxHeartbeats 1000000 in
theorem drift (hx:x∈Ioc 0 s) :
    (A c s x-x)*x*(1+x)*CD c s x=score₀ (ghost c s x) x :=by
  have hp:=hx.1
  have hk:0<1-c.q:=h.toSun.k_pos
  have hq:=h.left
  simp only [score₀,W₁,CD,AD,h.room_eq,P,Rock.L,Params.θ,ghost]
  unfold C cutoff Params.t Params.k
  dsimp
  field_simp;ring

theorem rise (hx:x∈Ioc 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C) : 0<CD c s x :=by
  have hv:=h.ghost_sun hx ht
  have hp:=hx.1
  rcases (h.rangeA hx).1.eq_or_lt with he|he
  · have ha:AD c s x=0:=by rw [AD,←he];simp
    have hq:=h.left
    have hh:C c s x<0:=hv.down
    unfold CD
    rw [ha,←he,mul_zero,sub_zero]
    exact sub_pos.mpr ((div_neg_of_neg_of_pos (by linarith only [hh]) hp).trans_le (by positivity))
  have hg:=score_peak hv hp he (ghost_peak _ _ _ hp) (h.boundW hx)
  rw [←h.drift hx] at hg
  exact pos_of_mul_pos_right hg (by positivity)
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
