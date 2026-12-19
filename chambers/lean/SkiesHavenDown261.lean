import SkiesHavenLight261
import SkiesHavenLinking261
import AscendValePosts261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
def Down (p:Params) (x:ℝ):=Cross p (vertex p) x ∧ deriv (δ p.field (vertex p)) x≤0
open FourCycles.Confinement FourCycles.One.Stable
theorem down_of_periodic (h:Mark p) (hg:0<grade p) (he:¬Sct.Expels p.field (vertex p)):∃x,Down p x:=by
  by_contra hn
  apply he
  intro G hG P x hP
  exfalso
  obtain ⟨u,_,hu,hh⟩:=launches hP.1 hG
  have hs:=periodic_fixed hP.1 hG h.zero (horiz p) hu (hh true)
  have hr:=disk_return hP.1 hG h.zero (horiz p) hu (hh true)
  obtain ⟨b,hb,hv⟩:=Vale.up_test h hg hu
  have hi (t:ℝ) (ht:t∈Icc b (u true)):=hr t ⟨hb.1.trans_le ht.1,ht.2⟩
  obtain ⟨r,hq,he,hj⟩:=find_cross false (f:=δ p.field (vertex p)) hb.2
    (fun r hr=>((hi r hr).regular h.zero).1.sub analyticAt_id) ⟨hv.le,(sub_eq_zero.mpr hs).le⟩
  exact hn ⟨r,⟨h.zero,h.range.1,hi _ hq,sub_eq_zero.mp he⟩,hj⟩
theorem Deck.Linking.down (h:v.Linking p f) (hn:¬Coast.Gust.Basis (-1) f):∃x,Down p x:=by
  obtain ⟨u,hu,hi⟩:=h.sector hn
  exact down_of_periodic u hu hi
end Chambers.Skies.Median.Haven