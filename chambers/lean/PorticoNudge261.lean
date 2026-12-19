import PorticoMarch261
import PorticoDune261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
open Data (span one)
def tune (u:Data) (x:ℝ):=aim u (Mu u-x) (x*a u*X u/(2*span (hot u)))
lemma first_tune:tune u 0=wind u:=by simp [tune,wind]
lemma score_tune (h:Tower u):score (tune u x)= -x*a u*X u/2:=by
  unfold tune;rw [gain h]
  have ht:=Data.span_pos (hot u)
  rw [show x*a u*X u/(2*span (hot u))*span (hot u)=x*a u*X u/2 by field_simp]
  linear_combination a u*(mueq (u:=u))
def insertD (v:Data) (t:ℝ):=v+(-score v/span t) • one t
lemma choose (h:Local.Quill u) {P:Set Data} (hp:P∈𝓝 (wind u)):
    ∃v,score v<0 ∧ Strong u v ∧ ∀t,insertD v t∈P:=by
  obtain ⟨r,hr,hi⟩:=Metric.mem_nhds_iff.mp hp
  have ht:Continuous (tune u):=by unfold tune aim row;fun_prop
  have hc:Continuous (fun v:Data=>dist v (wind u)+2*(-score v)):=by unfold score a c;fun_prop
  have ha:dist (tune u 0) (wind u)+2*(-score (tune u 0))<r:=by simpa [first_tune,flat_wind h.1]
  obtain ⟨x,hx,hw⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),x∈Ioo 0 (Mu u) from Ioo_mem_nhdsGT (mup h)).and
    (((hc.comp ht).continuousAt.eventually_lt_const ha).filter_mono nhdsWithin_le_nhds)).exists
  let v:=tune u x
  have hs:=mul_pos (mul_pos hx.1 h.1.up) (xp (u:=u))
  have hh:score v<0:=by unfold v;rw [score_tune h.1];linarith only [hs]
  have hd:Strong u v:=strong h.1 (sub_pos.mpr hx.2) (div_pos hs (mul_pos (by norm_num) (Data.span_pos _)))
  refine ⟨v,hh,hd,fun t=>hi (Metric.mem_ball.mpr ?_)⟩
  have hp:=Data.span_pos t
  have hu:=div_pos (neg_pos.mpr hh) hp
  have hj:dist (insertD v t) v≤2*(-score v):=by
    rw [insertD,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (Data.one_size t) hu.le).trans_eq (by field_simp)
  change dist v (wind u)+2*(-score v)<r at hw
  linarith only [dist_triangle (insertD v t) v (wind u),hj,hw]
theorem nudge (h:Tower u) (k:Crest f z) (hb:z∈box u) (ho:Solo f) (hn:¬Known f):
    ∃v∈box u,Cleared f v ∧ heat v<heat z:=by
  have ht:=k.quill ho hn
  have hc:=climb_box h ht hb
  unfold LiftBy at hc;rw [nhds_prod_eq] at hc
  obtain ⟨M,hM,N,hN,hc⟩:=eventually_prod_iff.mp hc
  obtain ⟨v,hv,hi,hj⟩:=choose ht hM
  have hu:=Local.arc k hv hi ho hn
  have hq:Continuous a:=by unfold a;fun_prop
  obtain ⟨R,hR,he⟩:=Metric.mem_nhds_iff.mp (ht.1.base.near.and (hq.continuousAt.eventually_ne ht.1.up.ne'))
  let G:=Data.slide z v
  have hs:Continuous (fun w:Data=>dist w z+2*(-score w)):=by unfold score a c;fun_prop
  have ha:dist (G 0) z+2*(-score (G 0))<R:=by simpa [G,Data.slide,ht.1.flat]
  have hh:=((hs.comp (Data.cont_slide (u:=z) (z:=v))).continuousAt.eventually_lt_const ha)
  obtain ⟨x,hx,hx',hg,hd⟩:=(hu.and ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    ((hN.and hh).filter_mono nhdsWithin_le_nhds))).exists
  let y:=G x
  have h₀:score y<0:=hx.2.1
  have hf (w:Data) (hw:dist w y≤2*(-score y)):Data.Open w ∧ a w≠0:=by
    apply he;apply Metric.mem_ball.mpr
    change dist y z+2*(-score y)<R at hd
    linarith only [dist_triangle w y z,hw,hd]
  obtain ⟨t,ht,hp⟩:=Data.choose_key hx.1 (hf y (by rw [dist_self];linarith only [h₀])).2
  let r:= -score y/span t
  have hr:0<r:=div_pos (neg_pos.mpr h₀) (Data.span_pos t)
  have hy:score y+r*span t=0:=by unfold r;rw [div_mul_cancel₀ _ (Data.span_pos _).ne'];ring
  let w:=Data.slide y (one t) r
  have hw:score w=0:=Data.one_score.trans hy
  have hz:z+x • insertD v t=w:=by
    have he:score y=x*score v:=by unfold y G;rw [Local.moved,k.1.flat,zero_add]
    unfold w insertD Data.slide r;rw [he,smul_add,smul_smul,show x*(-score v/span t)= -(x*score v)/span t by ring]
    unfold y G Data.slide;abel
  have hn':w∈box u ∧ heat w<heat z:=by
    have hk:=hc (hj t) hg hx'
    change score (z+x • insertD v t)=0→_ at hk
    simpa only [hz] using hk (hz.symm ▸ hw)
  have he:=included h hn'.1
  have hsig:Data.signal y 0≠2*t*r:=by
    intro hh;apply he.high.ne
    unfold heat w;rw [Data.one_signal,hh,sub_self]
  have hk:Data.Pennant f (y,t):=⟨hx,fun _=>hp⟩
  obtain ⟨_,_,_,_,hB,hC⟩:=hk.sprint ho ht hr hy hsig hf
  exact ⟨_,hn'.1,⟨he,hB,hC⟩,hn'.2⟩
end Hill
end Chambers.Portico
