import HingePierMeter261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}

open FourCycles Confinement One.Stable
def Bell (f:Coeff):=∃G,(field f).PeriodicOrbit G
theorem View.rings (h:View p f m z):Bell f ↔ Bell (raw p):=by
  obtain ⟨M,s,hd,hs,h,hz⟩:=h
  let j:=clockChange (raw p) s hs.ne'
  exact ⟨fun ⟨_,hg⟩=>⟨_,j.symm.periodic (h.conjugacy.symm.periodic hg)⟩,
    fun ⟨_,hg⟩=>⟨_,h.conjugacy.periodic (j.periodic hg)⟩⟩
theorem rings (h:p∈Ore.City) (hg:0<power p) (hc:Bell (raw p)):Ore.Lows p:=by
  obtain ⟨G,hG⟩:=hc
  let f:=raw p
  have hs:=h.room.surround hG
  obtain ⟨y,_,hy,ht⟩:=launches hG hs
  have hr:=on_rim hG hs h.axis.1 h.axis.2.2
  have hh:=fixed hr hG hy (ht true)
  have hx:=hr.all hy ((pegs _).mpr (ht true))
  obtain ⟨x,hp,hu⟩:=Ore.plus (Ore.flat ..) h ((Ore.jet p).symm ▸ hg) hy
  have hI:Rays f 0 x (y true):=fun t ht=>hx t ⟨hp.1.trans_le ht.1,ht.2⟩
  have hb:∀t∈Icc x (y true),AnalyticAt ℝ (gap f 0) t:=fun t ht=>
    ((hI t ht).regular h.axis.1.1).1.sub analyticAt_id
  obtain ⟨r,hr,he,hd⟩:=find_cross false hp.2 hb ⟨hu.le,hh.2.le⟩
  exact ⟨h,r,Hinge.low h.axis.zero ⟨hI r hr,he⟩ hd⟩
def Lost (f:Coeff) (m z:Plane):=Post f m z ∧ read f m z∈closure Ore.Bad
theorem Lost.bell (h:Lost f m z):Bell f:=by
  obtain ⟨_,_,G,hG⟩:=Ore.bad_low h.1.city h.2
  exact h.1.view.rings.mpr ⟨G,hG.orbit⟩
theorem Lost.gain (h:Lost (model b) (vertex b) z) (hb:Mark b):0<Ascend.Shelf.grade b:=
  h.1.view.grade (Ore.bad_limit h.1.city h.2) hb

end Pier

end Chambers.Hinge
