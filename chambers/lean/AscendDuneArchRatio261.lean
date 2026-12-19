import AscendDuneArchReturn261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
def ratio (p:Params) (u:ℝ):=(star p u-p.θ)/(width p u-p.θ)
theorem ratio_deriv (h:Sun p) (ha:idx p < a) (hb:a<port p) (he:0<width p a-p.θ):
    HasDerivAt (ratio p) ((1+a)/room p a*jump p a/(width p a-p.θ)) a:=by
  have hh:0<room p a:=by rw [room_id h];exact mul_pos h.k_pos (sub_pos.mpr hb)
  have hv:0<a:=(div_pos h.k_pos h.left).trans ha
  apply (((starD h ha).sub_const p.θ).div ((rateD h hv hh.ne').sub_const p.θ) he.ne').congr_deriv
  have hj:=impulse h ha
  field_simp at hj ⊢
  linear_combination (width p a-p.θ)*hj

theorem jump_nonpos (h:Sun p) (ht:p.θ<0) (hr:a≤largeRadius p):jump p a≤0:=by
  have hh:=h.left
  rw [radius h,le_div_iff₀ (by positivity)] at hr
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos h.k_pos (neg_pos.mpr ht)).le (by linarith only [hr])) (sq_nonneg _)

theorem peak_line (h:Rest p) (hq:1/3<p.q) (ht:p.θ<0) (he:room p p.A≠0)
    (hf:0<Ascend.score p) (hx:t∈Ioo (0:ℝ) 1) (hs:Ascend.score (line p t)=0):
    Peak (line p t):=by
  refine ⟨hq,?_⟩
  change largeRadius p<walk p t
  by_contra! hn
  have hi:=tall h.toSun ht h.away hf.le
  have hu:=hn.trans_lt (hierarchy h.toSun hq).2
  have hp:p.A<port p:=by
    unfold walk at hu
    by_contra! hm
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr hx.2).le]
  have hv:p.A<walk p t:=lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp) hx.1)
  have hw {a:ℝ} (ha:a∈Icc p.A (walk p t)):0<width p a-p.θ:=by
    rw [width,add_sub_cancel_left]
    have h₀:0<room p a:=by rw [room_id h.toSun];exact mul_pos h.k_pos (sub_pos.mpr (ha.2.trans_lt hu))
    exact mul_pos (div_pos (sub_pos.mpr (ht.trans h.away)) (unit_pos he)) (unit_pos h₀.ne')
  have hd {a:ℝ} (ha:a∈Icc p.A (walk p t)):=ratio_deriv h.toSun (hi.trans_le ha.1) (ha.2.trans_lt hu) (hw ha)
  have hanti:AntitoneOn (ratio p) (Icc p.A (walk p t)):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun _ ha=>(hd ha).continuousAt.continuousWithinAt)
      (fun _ ha=>(hd (interior_subset ha)).differentiableAt.differentiableWithinAt)
    intro a ha
    have ha:=interior_subset ha
    rw [(hd ha).deriv,room_id h.toSun]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (div_pos (add_pos zero_lt_one (h.pos.trans_le ha.1))
        (mul_pos h.k_pos (sub_pos.mpr (ha.2.trans_lt hu)))).le
      (jump_nonpos h.toSun ht (ha.2.trans hn))) (hw ha).le
  have hb:=hanti ⟨le_rfl,hv.le⟩ ⟨hv.le,le_rfl⟩ hv.le
  rw [score_star h.toSun hi] at hf
  have h₁:ratio p p.A<1:=by
    rw [ratio,initial he,div_lt_one (sub_pos.mpr (ht.trans h.away))]
    have h₀:=pos_of_mul_pos_right hf (tail h.toSun hi).le
    linarith only [h₀]
  have ha:=h.pos.trans hv
  have hz:Sun (line p t):=⟨ha,h.left,h.right,h.down,h.gap⟩
  rw [score_star hz (hi.trans hv),show (line p t).β=width p (walk p t) from (zeros h.toSun ha).2] at hs
  have h₂:width p (walk p t)=star p (walk p t):=
    sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (tail h.toSun (hi.trans hv)).ne')
  have h₃:ratio p (walk p t)=1:=by rw [ratio,←h₂,div_self (hw ⟨hv.le,le_rfl⟩).ne']
  exact (hb.trans_lt h₁).ne h₃
end Arch

end Chambers.Ascend.Dune
