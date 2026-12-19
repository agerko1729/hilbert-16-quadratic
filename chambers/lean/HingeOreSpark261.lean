import HingeOrePass261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)

def High (f:Coeff) (r:ℝ):Prop:=0<r ∧ (∀x∈Ioc 0 r,HasRay (field f) 0 x) ∧ 0<gap f 0 r
theorem shoots (h:Land f) (ht:tr f 0=0) (h₁:Hopf.first f 0=0) (h₂:0<Hopf.second f 0):
    ∃r,∀ᶠg in 𝓝 f,vel g 0=0→High g r:=by
  have hu:=Hopf.zeroTrace ht h.room.det
  have he:D4 (mode (field f) 0)=0:=by simpa [Hopf.first] using h₁
  let P:=order hu (F6 _ he) h₂.ne'
  have hv:0<P.c:=mul_pos (div_pos hu.wpos (pow_pos hu.wpos _)) h₂
  obtain ⟨R,hR,hw⟩:=short h.axis.zero ht h.room.det
  obtain ⟨r,hh,hs⟩:=Hopf.stable_test P hu (mul_pos hv one_pos) hR
  refine ⟨r,?_⟩
  have hp:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  filter_upwards [hp.eventually hw,hp.eventually hs] with g hw hs hg
  exact ⟨hh.1,fun _ hx=>hw hg _ ⟨hx.1,hx.2.trans_lt hh.2⟩,by have he:=hs hg;rw [mul_one] at he;exact he⟩
theorem spark (h:Weak f) (hf:Hopf.first f 0<0) (hr:0<r) (hε:0<ε):
    ∀ᶠg in 𝓝 f,Pinned g→High g r→0<tr g 0→Land g ∧ Pair g 0 ∧ Little g 0 ε:=by
  have hn:D4 (mode (field f) 0)<0:=neg_of_mul_neg_right hf (by norm_num)
  have hz:=h.1.axis.zero
  have hd:=h.1.room.det
  have hu:=Hopf.zeroTrace h.2.1 hd
  let P:=order hu (F4 _) hn.ne
  have hv:P.c<0:=mul_neg_of_pos_of_neg (div_pos hu.wpos (pow_pos hu.wpos _)) hn
  obtain ⟨s,hh,hs⟩:=Hopf.stable_test P hu (mul_pos_of_neg_of_neg hv neg_one_lt_zero) hr
  obtain ⟨_,_,hw⟩:=Hopf.cubic hz h.2.1 hd hf.ne
  have hp:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  filter_upwards [h.1.near,hp.eventually hs,hp.eventually (hw ε hε)] with g hg hs hw he ht hk
  have hl:=hg he
  have ht':gap g 0 s<0:=by have hx:=hs he.1;rw [mul_neg_one,neg_pos] at hx;exact hx
  obtain ⟨a,ha⟩:=(hl.guide hk).falls hh.1 ht' (fun x hx=>ht.2.1 x ⟨hx.1,hx.2.trans hh.2.le⟩)
  obtain ⟨G,hG,hsmall,_⟩:=(hw he.1).2 (mul_neg_of_pos_of_neg hk hf)
  exact ⟨hl,⟨_,_,_,ha,hh.2,fun x hx=>ht.2.1 x ⟨hh.1.trans_le hx.1,hx.2⟩,ht.2.2⟩,G,hG.1.1.1,hsmall⟩
def Right (g:Coeff) (ε:ℝ):=Land g→Pair g 0→0<tr g 0→Little g 0 ε→g∈U ∧ Rock.Spring.Access g
theorem landed (h:Land g) (ha:Pair g 0) (hh:0<tr g 0) (hj:g∈U ∧ Rock.Spring.Access g):
    Active g ∧ Reached g:=
  ⟨h.active hh.le ha.down,_,h.beam hh ha (Cove.live hj.1),hj.2⟩
theorem flame (h:Weak f) (hf:Hopf.first f 0<0) (hr:0<r) (hε:0<ε)
    (hp:∃ᶠg in 𝓝 f,Pinned g ∧ High g r ∧ 0<tr g 0 ∧ Right g ε):Reached f:=by
  apply h.active.approach
  refine (hp.and_eventually (spark h hf hr hε)).mono ?_
  rintro g ⟨⟨he,ht,hh,hj⟩,hk⟩
  obtain ⟨hl,ha,hb⟩:=hk he ht hh
  exact landed hl ha hh (hj hl ha hh hb)

end Ore

end Chambers.Hinge
