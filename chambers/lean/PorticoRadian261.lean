import PorticoGrove261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles.Confinement (HasRay)
open Hinge.Pier (Yard)
lemma shelf_rad (h:Yard f 0) (hz:tr f 0=0) (hn:Noncenter f):∃r,0<r ∧ Shelf f r ∧ gap f r≠0:=by
  obtain ⟨R,hR,ht⟩:=Hinge.Ore.short h.1.zero hz h.1.det
  obtain ⟨t,ht',hh⟩:=hn R hR
  exact ⟨t,ht'.1,fun _ hs=>ht.self_of_nhds h.1.zero _ ⟨hs.1,hs.2.trans_lt ht'.2⟩,hh⟩
variable {l:Ultrafilter Coeff} {e:Coeff→ℝ}
lemma on_rad (h:Yard f 0) (hz:tr f 0=0) (hn:Noncenter f) (hc:¬circuit f) (hl:↑l≤𝓝 f)
    (hp:∀ᶠg in (l:Filter Coeff),Alone g ∧ Hit g (e g)):
    ∃r,0<r ∧ Shelf f r ∧ gap f r≠0 ∧ ∀ᶠg in (l:Filter Coeff),e g<r:=by
  obtain ⟨x,he,hk⟩:=hits_limit (r:=e) h hc (tendsto_id.mono_left hl) (hp.mono fun _ hi=>⟨hi.2,hi.1.room.zero⟩)
  rcases hk with rfl|⟨hx,hs⟩
  · obtain ⟨r,hr,hs,hh⟩:=shelf_rad h hz hn
    exact ⟨_,hr,hs,hh,he.eventually_lt_const hr⟩
  obtain ⟨r,hr,hs,hh⟩:=hs.extend hx.1.pos h.1.zero hn
  exact ⟨_,hx.1.pos.trans hr,hs,hh,he.eventually_lt_const hr⟩
lemma Border.radian (h:Border f g) (ho:Solo f) (k:Yard g 0) (ht:tr g 0=0) (hc:¬circuit g):
    ∃r,Halo g 0 r:=by
  by_contra hz
  apply h.alone k ho
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have he:∀ᶠk in (l:Filter Coeff),∃x,Alone k ∧ Hit k x:=by
    filter_upwards [hh] with z hz
    obtain ⟨G,hG⟩:=hz.find
    obtain ⟨t,ht,_⟩:=hz.peg hG
    exact ⟨_,hz,ht⟩
  obtain ⟨r,hr⟩:=he.choice
  obtain ⟨y,hy,hs,hq,hgt⟩:=on_rad k ht (grove k hc ht) hc hl hr
  have hp:Skies.Median.Haven.Bare g 0 y:=⟨hy,hs,lt_of_le_of_ne (le_of_not_gt (fun h=>hz ⟨y,hy,hs,h⟩)) hq⟩
  have hu:Continuous (fun k:Coeff=>(k,(0:Plane))):=by fun_prop
  have ht:=((hu.tendsto g).mono_left hl).eventually (hp.stays k.1.zero ht k.1.det)
  obtain ⟨u,hh,hgt,ht⟩:=(hr.and (hgt.and ht)).exists
  exact (ht hh.1.room.zero).2.2.not_gt (hh.1.right hh.2 hgt (ht hh.1.room.zero).2.1)
lemma hot_sky (h:Yard f 0) (hz:tr f 0=0) (hc:¬circuit f) (hh:Halo f 0 y):∀ᶠg in 𝓝 f,Ruddy g→ClearSky g:=by
  have hm:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  have he:∀ᶠg in 𝓝 f,vel g 0=0→Yard g 0 ∧ Halo g 0 y:=by
    filter_upwards [(hm.tendsto f).eventually h.near,(hm.tendsto f).eventually (hh.stays h.1.zero hz h.1.det)] with g hu hv he
    exact ⟨hu he,hv he⟩
  filter_upwards [eventually_eventually_nhds.mpr he,Limit.simple_no_circuit h.1.simple h.1.inf hc] with g hi hc hg
  refine ⟨(hi.self_of_nhds hg.1).1,hc,?_⟩
  filter_upwards [hi,((Zeros.tr_continuous.comp hm).continuousAt (x:=g)).eventually_lt_const hg.2] with k hk hh he
  exact (hk he).2.touched (hk he).1 hh

end Chambers.Portico
