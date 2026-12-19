import PorticoAim261
import PorticoDrop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model score)
variable {z:Data} {e:ℝ} {d:Coeff}
def Slab (H:Signed (field f) 0) (r:ℝ) (g d:Coeff):=
  vel g 0=0→Yard g 0 ∧ (∀x,Unit g x→x<r) ∧ (Draft g d→¬circuit g) ∧ ∀x∈Ioo 0 r,gap g x=x*front H (g,x)
lemma slab (h:Quill u) (hn:¬neutral (model u)) (hs:Hill.Strong u z)
    (H:Signed (field (model u)) 0) (hr:0<r):
    ∃t∈Ioc 0 r,∀ᶠv:Coeff×Coeff in 𝓝 (model u,Data.delta z),Slab H t v.1 v.2:=by
  obtain ⟨T,hT,ht⟩:=FourCycles.Confinement.prod_radius (physical H (weak u))
  let t:=min r T
  have hp:0<t:=lt_min hr hT
  refine ⟨t,⟨hp,min_le_left ..⟩,?_⟩
  have hv:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  have hh:=((hv.tendsto (model u)).eventually (Data.yard h.1.base).near).and ((Hill.narrow h.1 hn hp).and ht)
  filter_upwards [hs,(continuous_fst.tendsto _).eventually hh] with v hh hj he
  exact ⟨hj.1 he,hj.2.1 (hj.1 he),hh (hj.1 he),fun x hx=>(hj.2.2 x (by rw [abs_of_pos hx.1];exact hx.2.trans_le (min_le_right ..)) he hx.1).2⟩
lemma follow {k:Coeff} (ho:Solo k) (hj:JoinedIn U (-k) g) (hr:Ruddy g) (he:0≤e)
    (hs:∀t∈Icc 0 s,Slab H r (glide z g e t) (shunt z e))
    (ht:∀t∈Ioc 0 s,∀x∈Ioo 0 r,front H (glide z g e t,x)<0):
    ∀t∈Icc 0 s,JoinedIn U (-k) (glide z g e t):=by
  let G:=glide z g e
  have hc:Continuous G:=by unfold G glide;fun_prop
  have h₀:JoinedIn U (-k) (G 0):=by simpa [G,glide_zero] using hj
  refine Data.suggest (A:=G) (B:=JoinedIn U (-k)) h₀ hc.continuousOn (fun _ h=>(Duet.Hyper.near_join h.target_mem).mono fun _ hh=>h.trans hh) ?_
  intro t ha hb
  have hd:=ruddy (z:=z) hr he ha.1.le
  obtain ⟨hy,hn,hu,hf⟩:=hs _ ⟨ha.1.le,ha.2⟩ hd.1
  have hl:∃ᶠx in 𝓝[<] t,∃ᶠw in 𝓝 (G x),Alone w:=by
    refine (hb.and_eventually (show ∀ᶠx in 𝓝[<] t,x∈Ioo 0 t from Ioo_mem_nhdsLT ha.1)).mono ?_
    rintro x ⟨h,hx⟩ hv
    have hh:=ruddy (z:=z) hr he hx.1.le
    exact hv.self_of_nhds (ho.alone h ((hs x ⟨hx.1.le,hx.2.le.trans ha.2⟩ hh.1).1) hh.2)
  have hloop:=hu (draft rfl (lining (z:=z) (g:=g) e t) hl)
  have ha':G t∈U:=by
    by_contra hi
    have hn':=not_not.mp (mt (regular_iff _).mpr hi)
    obtain ⟨x,hx⟩:=find hy (((hn'.resolve_left (hy.1.nobad hd.2.ne)).resolve_left hy.1.inf).resolve_right hloop)
    have hp: x∈Ioo 0 r:=⟨hx.1.1.pos,hn _ hx⟩
    exact ((hf _ hp).trans_lt (mul_neg_of_pos_of_neg hp.1 (ht _ ha _ hp))).ne hx.1.2
  obtain ⟨_,hu,hv⟩:=(hb.and_eventually (((hc.tendsto _).eventually (Duet.Hyper.near_join ha')).filter_mono nhdsWithin_le_nhds)).exists
  exact hu.trans hv.symm
lemma regular_arc (h:Quill u) (hz:score z<0) (hn:¬neutral (model u)) (hs:Hill.Strong u z) (ho:Solo f):
    ∃r>0,∀ᶠe in 𝓝[>] (0:ℝ),∀ᶠg in 𝓝 (model u),Alone g→JoinedIn U (-f) g→
      ∀t∈Icc 0 r,Ruddy (glide z g e t) ∧ JoinedIn U (-f) (glide z g e t):=by
  obtain ⟨B⟩:=(weak u).sectionFlow
  obtain ⟨S,hS,hw⟩:=shower h hz B
  obtain ⟨M,hM,_,hd,_⟩:=h.street B
  obtain ⟨R,hR,hv⟩:=slab h hn hs B (lt_min hM hS)
  let G:=fun v:Drop=>(glide z v.1 v.2.1 v.2.2,shunt z v.2.1)
  have hc:Continuous G:=by unfold G glide shunt;fun_prop
  have ht:Tendsto G (𝓝 (model u,0,0)) (𝓝 (model u,Data.delta z)):=by simpa [G,glide_zero,shunt_zero] using hc.tendsto (model u,0,0)
  obtain ⟨T,hT,hg⟩:=enclose (ht.eventually hv)
  refine ⟨min S T,lt_min hS hT,?_⟩
  filter_upwards [hw,Ioo_mem_nhdsGT hT] with e hw he
  filter_upwards [hw,hg,hd] with g hw hg hd ha hj t ht
  have h₀:Ruddy g:=⟨ha.room.zero,ha.red⟩
  refine ⟨ruddy h₀ he.1.le ht.1,follow (H:=B) (r:=R) ho hj h₀ he.1.le ?_ ?_ t ht⟩
  · intro t ht
    exact hg (e,t) ⟨⟨he.1.le,he.2.le⟩,ht.1,ht.2.trans (min_le_right ..)⟩
  intro t ht x hx
  have hi:=lower_arc hw ⟨ht.1,ht.2.trans (min_le_left ..)⟩ ⟨hx.1.le,hx.2.le.trans (hR.2.trans (min_le_right ..))⟩
  exact hi.trans_le ((hd ha).2.2 x ⟨hx.1,hx.2.trans_le (hR.2.trans (min_le_left ..))⟩)
end Local
end Chambers.Portico
