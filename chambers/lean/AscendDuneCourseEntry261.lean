import AscendDuneCourseStore261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

open FourCycles.Confinement (c₁ c₂ slope)
open Channel (Lane)
theorem Track.code (h:Track g d a t):ContinuousAt (fun r=>codeP (g r)) t:=by
  have hq:ContinuousAt (fun u=>(g u).q) t:=by rw [show (fun u=>(g u).q)=fun _=>(g t).q from funext h.q];fun_prop
  have hC:ContinuousAt (fun u=>(g u).C) t:=by rw [show (fun u=>(g u).C)=fun _=>(g t).C from funext h.C];fun_prop
  have ha:=h.A.continuousAt
  have he:=h.e.continuousAt
  have hj:=h.j.continuousAt
  have hv:ContinuousAt (fun u=>(g u).t) t:=by
    rw [show (fun u=>(g u).t)=fun _=>(g t).t by funext u;unfold Params.t;rw [h.q]]
    fun_prop
  unfold Shelf.code Ascend.height Ascend.base Ascend.ceiling;fun_prop
theorem minor (h:Lane c) (hy:0<y) (hu:y<c.A) (he:(1+c.q)*y≤c.q*c.A):
    0<c.R y:=by
  have hw:(1+c.q)*(1-c.A)*y-c.q*c.A≤0:=by
    linarith only [he,mul_pos (mul_pos (add_pos zero_lt_one h.left) h.pos) hy]
  have hh:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c.t) hw) (sq_nonneg y)
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have ht:c.C<c.θ:=by unfold Params.θ;exact lt_add_of_pos_right _ (by positivity)
  apply h.close (by linarith) hu hy.ne'
  unfold Rock.L;linarith only [hh,ht]
theorem curvature (h:Sun p) :remainder p p.A p.A=Rock.K p p.A:=by
  have ha:=h.pos
  have hq:=h.left
  unfold remainder c₁ c₂ Rock.K Rock.L Rock.H Params.t
  field_simp;ring
theorem slope_neg (h:Lane p) (he:lo p≤0) (hv : p.R p.A=0) (hw : ∀ y∈Ioo 0 p.A, 0≤p.R y) : slope p p.A<0 := by
  have ha := h.pos
  have hc : ContinuousAt (remainder p p.A) p.A := by
    unfold remainder
    fun_prop (disch := positivity)
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y in 𝓝[<] p.A, y∈Ioo 0 p.A from Ioo_mem_nhdsLT ha).and
    ((hc.eventually_mem (Iio_mem_nhds ((curvature h.toSun).trans_lt (h.center he)))).filter_mono nhdsWithin_le_nhds)).exists
  have hs := secant (p:=p) ha.ne' hy.1.ne'
  rw [hv] at hs
  have hj := mul_neg_of_pos_of_neg (sq_pos_of_neg (sub_neg.mpr hy.2)) he
  exact neg_of_mul_pos_left (by linarith only [hs,hj,hw y hy]) (sub_neg.mpr hy.2).le


end Course
end Chambers.Ascend.Dune
