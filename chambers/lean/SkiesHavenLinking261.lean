import SkiesHavenSteep261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Coast
namespace Deck
variable (v:Deck) (p:Params)
def pin:Coeff×Plane:=(v.rf p,v.rise p (Ascend.vertex p))
def Active:Prop:=v.fit p∧ Quay p∧ 0<v.L p∧v.left<0
def Linking (f:Coeff):Prop:=v.Active p ∧ Crossed f (v.pin p)
variable {v p} {w:Data} {f:Coeff}
theorem Active.install (h:v.Active p):∃w,v.Installed p w:=v.install h.1 h.2.1 h.2.2.1 h.2.2.2
theorem Installed.active (h:v.Installed p w):v.Active p:=⟨h.go,h.quay,h.high,h.left⟩
theorem Installed.pin_eq (h:v.Installed p w):v.pin p=(w.f,w.q):=by
  rw [pin,h.eq,h.edge,Deck.edge,apex p h.quay.A]
theorem Installed.link (h:v.Installed p w):v.Linking p f ↔ Holds (-1) w f:=by
  rw [Linking,h.pin_eq,and_iff_right h.active,crossed_iff h.h h.weak h.south h.m]
theorem Active.zero (h:v.Active p):vel (v.pin p).1 (v.pin p).2=0:=by
  obtain ⟨w,hw⟩:=h.install
  rw [hw.pin_eq];exact hw.h.zn.2.1
theorem Linking.join {g:Coeff} (h:v.Linking p f) (k:v.Linking p g):JoinedIn U f g:=by
  obtain ⟨w,hw⟩:=h.1.install
  exact (hw.link.mp h).join (hw.link.mp k)
theorem Linking.prepend {g:Coeff} (h:v.Linking p f) (k:JoinedIn U g f):v.Linking p g:=by
  obtain ⟨w,hw⟩:=h.1.install
  exact hw.link.mpr ((hw.link.mp h).prepend k)
theorem Installed.wakes (h:v.Installed p w) (he:v.Linking p f) (hn:¬Gust.Basis (-1) f):Wave.Tide.Extra w:=by
  have hh:=h.link.mp he
  have hj:ell w<0:=lt_of_not_ge fun hv=>hn (Gust.basis_above h.h h.weak h.south h.m hh hv)
  obtain ⟨z,hz,_⟩:=hh
  have ht:eve (atRate w z)<0:=by rw [eve,reset,weak_zero h.h h.weak];exact h.m
  have hw:=Wave.Tide.sink_wakes hz ht hj
  rw [reset,weak_zero h.h h.weak] at hw
  exact ⟨h.h,h.weak,h.south,hj,h.m,hw⟩
theorem Linking.sector (h:v.Linking p f) (hn:¬Gust.Basis (-1) f):
    Ascend.Basin.Mark p ∧ 0<Ascend.Shelf.grade p ∧ ¬Sct.Expels p.field (Ascend.vertex p):=by
  obtain ⟨w,hw⟩:=h.1.install
  obtain ⟨_,_,_,hj,_,hv⟩:=hw.wakes h hn
  have hi:=Gust.not_strict hw.h hw.weak hj hv
  have hu:=mt (hw.coast.pull_expels rfl) hi
  rw [(hw.coast.position hw.weak).2,hw.coincide] at hu
  have hp:=hw.coast.small_direction rfl hw.m
  rw [hw.coincide] at hp
  have he: p.field.eval (Ascend.vertex p)=0:=by
    rw [←apex p hw.quay.A];exact equilibrium hw.quay.A.ne' hw.quay.flat
  have ha:=necessary hp hw.quay.pole hw.quay.back he hw.quay.A hu
  have hz:=hw.coast.arrival rfl hw.weak (hw.coincide.symm ▸ ha) hj
  rw [hw.coincide] at hz
  exact ⟨hz.1,hz.2,hu⟩
end Deck
end Chambers.Skies.Median.Haven