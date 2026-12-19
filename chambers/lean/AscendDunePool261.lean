import AscendDuneShared261
import AscendDuetBanks261
import AscendRoofTriple261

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

theorem Sun.flip (h : Sun c) : Sun c.flipped := ⟨one_div_pos.mpr h.pos,h.left,h.right,h.down,h.gap⟩
theorem Sun.well (h : Sun c) (ht : c.θ<0) (hf : Pure (model c)) (hy : 0<m.2) (he : c.field.eval m=0) : Well c m :=
  ⟨h.large ht,hy,he,(determinant ..).trans_gt (hf _ ((evalu ..).symm.trans he)),fun _ hv h₀=>h.upper_eq hf hy he hv h₀⟩
theorem Good.back_well (h : Good c) (ht : c.θ<0) : ∃z,Well c.flipped z ∧ 0<c.flipped.field.trace z := by
  have hw := h.toSun.large ht
  obtain ⟨z,he,hy⟩ := Duets.find_zero hw.mirror
  have hf := h.toSun.flip.well ht (hw.pure_back h.pure) hy he
  have ha : c.flipped.α<0 := (c.flipped_residues h.pos).1.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos h.away) h.pos)
  have hh : 0<c.flipped.R c.flipped.A := neg_neg_iff_pos.mp (by
    simpa only [zero_mul] using (div_lt_iff₀ (add_pos zero_lt_one hw.mirror.pos)).mp ha)
  refine ⟨z,hf,?_⟩
  rw [(station h.toSun.flip he).2.2.2.2,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr ((hf.sign_R hw.mirror.pos).1.mp hh)) (add_pos zero_lt_one hy)) hy

theorem Glass.total (h : Glass n c m z) : c.field.cycles.encard=n := by
  rw [←model_field]
  exact congrArg Prod.fst h.count
theorem Glass.nest (h : Glass n c m z) : (c.field.nest m).encard=n := by
  rw [←model_field]
  exact congrArg Prod.snd h.count
theorem Glass.only (h : Glass n c m z) : c.field.cycles=c.field.nest m := by
  apply Eq.symm
  exact (Set.finite_of_encard_le_coe h.total.le).eq_of_subset_of_encard_le' (fun _ hh=>hh.1)
    (h.total.trans h.nest.symm).le
theorem Glass.mark (h : Glass n c m z) (hn : n≠0) : m∈c.field.marks := by
  change (c.field.nest m).Nonempty
  rw [←encard_pos,h.nest];exact_mod_cast Nat.pos_of_ne_zero hn
theorem Glass.no_other (h : Glass n c m z) {s : Plane} (hm : s∈c.flipped.field.marks) (hy : 0<s.2) : False := by
  have hn := (c.flipped.flipConjugacy h.toSun.flip.pos.ne').mark hm
  change c.flipped.flipPoint s∈c.flipped.flipped.field.marks at hn
  rw [c.flipped_flipped h.pos.ne'] at hn
  have hv : (c.flipped.flipPoint s).2<0 := div_neg_of_neg_of_pos (neg_neg_of_pos hy) h.toSun.flip.pos
  obtain ⟨G,hG⟩ := hn
  have hh := h.only.subset hG.1
  obtain ⟨a,_,_,he⟩ := periodic_orbit_mark hG.1.1
  rw [he _ hG.2.1 hG.2.2,←he _ hh.2.1 hh.2.2] at hv
  exact h.up.not_gt hv

theorem Backing.no_back_roof (h : Backing n b c m z) (ht : c.θ<0) : ¬Nonempty (Roof c.flipped) := by
  rintro ⟨u⟩
  obtain ⟨a,ha,hh⟩ := h.good.back_well ht
  have hf := ha.region.finite_fixed ((h.toSun.large ht).pure_back h.pure)
  obtain ⟨x,hx⟩ := ha.roof_cycle hh u hf (ha.roof_mark hh u hf)
  exact h.toGlass.no_other ⟨_,strong_orbit hx.periodic hx.zero (horiz _) hh.ne' hx.surrounds⟩ hx.pos

end Chambers.Ascend.Dune
