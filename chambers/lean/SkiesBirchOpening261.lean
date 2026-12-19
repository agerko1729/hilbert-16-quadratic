import AscendStack261
import SkiesBirchEmber261
import SkiesBirchMissed261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open FourCycles.Confinement
open Coast
variable {w:Trine.Data}
theorem newCount (h:v.Installed p w):((field w.f).nest w.q).encard=(p.field.nest (vertex p)).encard:=by
  generalize he:h.coast=k
  have he':k.par=p:=he ▸ h.coincide
  have hu:=k.count
  rw [(k.position h.weak).2,he'] at hu
  exact hu
theorem turn {m:Plane} (hr:p.field.eval m=0) (hi:0<m.2)
    (hh:(p.field.nest m).Nonempty):∃x,Cross p m x:=by
  obtain ⟨x,hx,hv⟩:=encard_pos.mp ((encard_pos.mpr hh).trans_le (Ascend.nest_hits p m))
  exact ⟨x,hr,hi,hx,sub_eq_zero.mp hv⟩
theorem edge (h:v.Installed p w) (he:((field w.f).nest w.q).Nonempty):∃x,Cross p (vertex p) x:=by
  rw [←encard_pos,newCount h,encard_pos] at he
  exact turn (state h).zero (state h).pos he
theorem opening (h:Outer 1 w):∃(v:Deck)(p:Params),Ember p ∧ v.Installed p w:=by
  have he:0<ell w:=by simpa using h.sign
  have hd:0<(hi w).δ:=by
    rw [flat_bar h.h h.zero]
    exact lt_of_not_ge fun hv=>he.not_ge (show Head w from ⟨h.h,h.zero,h.south.le,hv⟩).ell.le
  have hc:split w<w.C:=by
    apply sub_neg.mp
    exact lt_of_not_ge fun hv=>he.not_ge (show Land w from ⟨h.h,h.zero,h.south.le,hv⟩).ell.le
  obtain ⟨q,ho,k⟩:=Coast.high h.h (weak_turn h.h h.zero) hd
  have hb:=k.back_pos ho (seat_neg h.h h.zero.le hc.le)
  have ht:=k.attained ho h.zero hb h.left
  have ha:0<k.par.θ:=(k.small_direction ho h.left).θ
  obtain ⟨r,hr,hj⟩:=origin ht
  have hi:grade k.par<0:=hj.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) he)
  have hu:((field w.f).nest w.q).Nonempty:=encard_ne_zero.mp (h.few.2.trans_ne one_ne_zero)
  exact ⟨_,_,⟨state ht,ha,ht.quay.opens,hi,edge ht hu⟩,ht⟩
theorem clean (h:v.Installed p w) (ht:Cool p) (hg:0≤grade p) (he:Focused.strength p<5):Hopf.Clean w.f w.q:=by
  have hv:=ht.expels (.inr he)
  have hp:=h.coast.pull_expels rfl (by rwa [(h.coast.position h.weak).2,h.coincide])
  have hk:=hp.clean.no_neutral (wraps h.h h.coast.ht)
  apply void_clean h.h h.weak _ (unharmed h ht (ht.no_fire hg he.le))
  intro G hG
  obtain ⟨x,hx⟩:=edge h ⟨_,Return.orbit_isolated hk hG,(field_eval ..).trans h.h.zn.2.1,wraps h.h h.coast.ht _ hG⟩
  exact ht.no_up hg he.le hx
end Chambers.Skies.Median.Haven.Birch