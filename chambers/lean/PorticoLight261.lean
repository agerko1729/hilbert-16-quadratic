import PorticoPlume261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles.Confinement (HasRay)
open Hinge.Pier (Yard)
lemma shelf_zero (h:Hearth f 0) (hn:Noncenter f):∃r,0<r ∧ Shelf f r ∧ gap f r≠0:=by
  obtain ⟨R,hR,ht⟩:=Hinge.Ore.short h.room.zero h.flat h.room.det
  obtain ⟨t,ht',hh⟩:=hn R hR
  exact ⟨t,ht'.1,fun _ hs=>ht.self_of_nhds h.room.zero _ ⟨hs.1,hs.2.trans_lt ht'.2⟩,hh⟩
variable {l:Ultrafilter Coeff} {e:Coeff→ℝ}
lemma on_shelf (h:Hearth f 0) (hn:Noncenter f) (hc:¬circuit f) (hl:↑l≤𝓝 f)
    (hp:∀ᶠg in (l:Filter Coeff),Alone g ∧ Hit g (e g)):
    ∃r,0<r ∧ Shelf f r ∧ gap f r≠0 ∧ ∀ᶠg in (l:Filter Coeff),e g<r:=by
  have hv:∀ᶠg in (l:Filter Coeff),∃G,(field g).PeriodicOrbit G ∧ FourCycles.launch 0 (e g)∈G:=by
    filter_upwards [hp] with g hh
    obtain ⟨G,he,hG⟩:=hh.2.1.orbit hh.1.good.1 (sub_eq_zero.mp hh.2.2)
    exact ⟨G,hG.periodic,(he.symm.subset (mem_singleton _)).1⟩
  obtain ⟨p,ht,hs⟩:=Limit.periodic_point (tendsto_id.mono_left hl) h.room.simple h.room.inf hc hv
  have he:Tendsto e l (𝓝 p.1):=by simpa [FourCycles.launch] using ht.fst_nhds
  have hy:p.2=0:=(show 0=p.2 by simpa [FourCycles.launch] using ht.snd_nhds).symm
  have hpos:0≤p.1:=ge_of_tendsto he (hp.mono (fun _ h=>h.2.1.pos.le))
  obtain ⟨r,hr,hR,hv⟩:∃r,p.1<r ∧ Shelf f r ∧ gap f r≠0:=by
    rcases hpos.eq_or_lt with hz|hx
    · rw [←hz];exact shelf_zero h hn
    rcases hs with hh|⟨G,hG,hp⟩
    · have eq:=h.unique _ hh.1 hh.2
      rw [eq] at hx;exact (lt_irrefl _ hx).elim
    have hr:=Hinge.on_rim hG (h.room.surround hG) h.yard.2.1 h.yard.2.2
    have hk:FourCycles.launch 0 p.1∈G:=by
      have hv:FourCycles.launch 0 p.1=p:=by ext <;>simp [FourCycles.launch,hy]
      rw [hv];exact hp
    exact Shelf.extend (hr.all hx ((Hinge.pegs _).mpr hk)) hx h.room.zero hn
  exact ⟨_,hpos.trans_lt hr,hR,hv,he.eventually_lt_const hr⟩
lemma Border.light (h:Border f g) (ho:Solo f) (k:Hearth g 0) (hn:Noncenter g) (hc:¬circuit g):
    ∃r,Halo g 0 r:=by
  by_contra hz
  apply h.alone k.yard ho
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
  obtain ⟨y,hy,hs,hq,hgt⟩:=on_shelf k hn hc hl hr
  have hp:Skies.Median.Haven.Bare g 0 y:=⟨hy,hs,lt_of_le_of_ne (le_of_not_gt (fun h=>hz ⟨y,hy,hs,h⟩)) hq⟩
  have hu:Continuous (fun k:Coeff=>(k,(0:Plane))):=by fun_prop
  have ht:=((hu.tendsto g).mono_left hl).eventually (hp.stays k.room.zero k.flat k.room.det)
  obtain ⟨u,hh,hgt,ht⟩:=(hr.and (hgt.and ht)).exists
  exact (ht hh.1.room.zero).2.2.not_gt (hh.1.right hh.2 hgt (ht hh.1.room.zero).2.1)
lemma Border.roomy (h:Border f g) (ho:Solo f) (k:Hearth g 0) (hn:Noncenter g) (hc:¬circuit g)
    (hb:¬Branded g 0):Shelter f g:=by
  obtain ⟨r,hr⟩:=h.light ho k hn hc
  exact sheltered h k.room.zero k.flat (k.mild hr hc hb)
end Chambers.Portico
