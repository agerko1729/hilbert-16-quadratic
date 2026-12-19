import AscendDuneRillChord261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Chord
open Arch
open Arch.Reel (Design Pole)
open Arch.Knit (stem Vars Graph key)
open Boom.Splash.Pond (readP read_reg root_read)
open FourCycles.Confinement (Signed)
variable (a:Design p) (V:Signed (field (model p)) (vertex p))

open FourCycles.Focus.General
theorem order_test (h:Pole p) {n:ℕ} (P:LyapOrder (field (model p)) (vertex p) n)
    (hP:0<P.c*s):∃r,0<r∧Duets.Stem p (vertex p) r∧0<Δ p (vertex p) r*s:=by
  have ht:=h.zeroTrace
  obtain ⟨V⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay V ht)
  obtain ⟨r,hr,h₁⟩:=Chambers.Hopf.stable_test P ht hP hR
  have hu:=hg.self_of_nhds
  have hs:Duets.Stem p (vertex p) r:=by
    simp only [FourCycles.Flow.field_coefficients,model_field] at hu
    exact fun y hy=>hu y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) h.rest.zero hy.1
  have hv:=h₁.self_of_nhds ((evalu ..).symm.trans h.rest.zero)
  exact ⟨r,hr.1,hs,by simpa [Chambers.Hopf.displacement,model_field] using hv⟩
theorem first_zero (h:Pole p) (hs:Ascend.score p=0):Chambers.Hopf.first (model p) (vertex p)=0:=by
  have he:=h.rest.first
  rw [hs,mul_zero,mul_eq_zero] at he
  exact he.resolve_left (pow_ne_zero _ h.rest.freq_pos.ne')
theorem size (h:Pole p) (hz:Ascend.score p=0) (hf:Boom.Floor p (vertex p)):Focused.strength p≤5:=by
  by_contra! hs
  have hw:=first_zero h hz
  have ha:=h.rest.second hw (s:=(-1:ℝ)) (by linarith only [hs])
  have he:Chambers.Hopf.second (model p) (vertex p)<0:=by linarith only [ha]
  have hd:D4 (mode (field (model p)) (vertex p))=0:=by simpa [Chambers.Hopf.first] using hw
  have:=h.zeroTrace.wpos
  let P:=order h.zeroTrace (F6 _ hd) he.ne
  have hP:P.c<0:=mul_neg_of_pos_of_neg (by positivity) he
  obtain ⟨r,hr,hS,hV⟩:=order_test h P (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num))
  linarith only [hV,hf r hr hS]
theorem jet_outer (h:Pole p) (hz:Ascend.score p=0) (hs:Focused.strength p=5):Outer p (vertex p) 0:=by
  have hw:=first_zero h hz
  have hd:D4 (mode (field (model p)) (vertex p))=0:=by simpa [Chambers.Hopf.first] using hw
  obtain ⟨he,hg⟩:=h.rest.third hw h.angle hs
  have:=h.zeroTrace.wpos
  let P:=order h.zeroTrace (F8 _ hd he) hg.ne'
  have hP:0<P.c:=mul_pos (by positivity) hg
  obtain ⟨r,hr,hS,hV⟩:=order_test h P (mul_pos hP (show (0:ℝ)<1 from zero_lt_one))
  exact ⟨r,hr,hS,by simpa using hV⟩

end Chord
end Stream.Rill
end Chambers.Ascend.Dune
