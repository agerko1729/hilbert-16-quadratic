import HingePierKite261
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
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Ascend (regular_ray fit_reg gapD rad)
open Ascend.Basin.Vale
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Ascend.Shelf (grade)

open FourCycles Confinement One.Stable
open FourCycles.Focus.General (D4 mode F4 order)
theorem red (hp:Yard f m) (ht:tr f m=0) (hh:0<Chambers.Hopf.first f m) (hr:0<r):∃x∈Ioo 0 r,0<gap f m x:=by
  have hn:0<D4 (mode (field f) m):=pos_of_mul_pos_right hh (by norm_num)
  have hu:=Chambers.Hopf.zeroTrace ht hp.1.det
  let P:=order hu (F4 _) hn.ne'
  have hv:0<P.c:=mul_pos (div_pos hu.wpos (pow_pos hu.wpos _)) hn
  obtain ⟨y,hy,hs⟩:=Chambers.Hopf.stable_test P hu (mul_pos hv one_pos) hr
  have hi:=hs.self_of_nhds hp.1.zero
  rw [mul_one] at hi
  exact ⟨y,hy,hi⟩
def Lip (f:Coeff) (m:Plane) (x y:ℝ):=x<y ∧ Rays f m x y ∧ 0<gap f m x ∧ gap f m y=0
theorem lip (hp:Yard f m) (ht:tr f m=0) (hh:0<Hopf.first f m) (hg:Bell f):∃x y,Lip f m x y:=by
  obtain ⟨G,hG⟩:=hg
  have hs:=hp.1.surround hG
  obtain ⟨y,_,hy,ht'⟩:=launches hG hs
  have hr:=on_rim hG hs hp.2.1 hp.2.2
  have hj:=Hinge.fixed hr hG hy (ht' true)
  have hx:=hr.all hy ((pegs _).mpr (ht' true))
  obtain ⟨x,hx',hu⟩:=red hp ht hh hy
  exact ⟨x,y true,hx'.2,fun t ht=>hx t ⟨hx'.1.trans_le ht.1,ht.2⟩,hu,hj.2⟩
theorem Lip.fold (h:Lip f m x y) (he:vel f m=0) (hd:¬Down f m):deriv (gap f m) y=0:=by
  have ha:∀ᶠz in 𝓝 y,HasRay (field f) m z:=by
    have hc:ContinuousAt (fun t:ℝ=>((f,m),t)) y:=by fun_prop
    exact hc.eventually (passes ((field_eval ..).trans he) (h.2.1 y ⟨h.1.le,le_rfl⟩)).2
  obtain ⟨l,r,hr,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp ha
  have hv:IsLocalMin (gap f m) y:=by
    filter_upwards [Ioo_mem_nhds h.1 hr.2] with t ht
    rw [h.2.2.2];by_contra! hn
    exact hd ⟨x,t,ht.1,fun z hz=>(le_total z y).elim (fun he=>h.2.1 z ⟨hz.1,he⟩)
      (fun he=>hs ⟨hr.1.trans_le he,hz.2.trans_lt ht.2⟩),h.2.2.1,hn⟩
  exact hv.deriv_eq_zero
theorem Go.opens (hp:Go b):∀ᶠt in 𝓝[>] (0:ℝ),Down (model (shift b t)) (vertex (shift b t)):=by
  obtain ⟨h,z,hz⟩:=hp
  let f:=model b
  let m:=vertex b
  have ht:0<grade b:=hz.gain h
  have hv:0<Chambers.Hopf.first f m:=(grade_pos h).mp ht
  have he:=hz.1.room.zero
  have hm:=(moves h).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  by_cases hh:Down f m
  · obtain ⟨x,y,hg⟩:=hh
    exact (hm.eventually (hg.near he)).mono fun _ h=>⟨x,y,h⟩
  obtain ⟨x,y,hl⟩:=lip hz.1.yard hz.1.flat hv hz.bell
  have hj:Cross b (vertex b) y:=⟨h.zero,h.pos,hl.2.1 _ ⟨hl.1.le,le_rfl⟩,sub_eq_zero.mp hl.2.2.2⟩
  filter_upwards [collapse h ht hj (hl.fold he hh),hm.eventually (hl.2.1.near he),
    hm.eventually ((cont_gap he (hl.2.1 _ ⟨le_rfl,hl.1.le⟩)).eventually_const_lt hl.2.2.1)] with t hy hv hx
  exact ⟨x,y,hl.1,hv,hx,hy⟩

end Pier

end Chambers.Hinge
