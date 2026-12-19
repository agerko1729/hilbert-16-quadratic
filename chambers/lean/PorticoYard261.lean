import PorticoPennant261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z:Data} {s r:ℝ}
def span (t:ℝ):=1+3*t^2
lemma span_pos (t:ℝ):0<span t:=by unfold span;positivity
lemma one_H:H (slide u (one t) s) t=H u t:=by simp [slide,H,P,R,one,a,b,c,d];ring
lemma one_score:score (slide u (one t) s)=score u+s*span t:=by simp [slide,score,one,a,c,span];ring
lemma one_signal:signal (slide u (one t) s) 0=signal u 0-2*t*s:=by simp [slide,signal,one,b,d];ring
lemma one_size (t:ℝ):‖one t‖≤2*span t:=by
  change max (max |(1:ℝ)| |-4*t|) (max |3*t^2| |(0:ℝ)|) ≤ _
  simp only [span,max_le_iff,abs_le]
  repeat' constructor
  all_goals nlinarith only [sq_nonneg t,sq_nonneg (t+1),sq_nonneg (t-1)]
lemma tilt (t:ℝ):∃X Y:ℝ,X*(t^3-3*t)+Y*(3*t^2-1)/2=t^2:=by
  by_cases h:3*t^2-1=0
  · have hn:t≠0:=by intro he;rw [he] at h;norm_num at h
    have hk:t^2-3≠0:=by linarith only [h]
    exact ⟨t/(t^2-3),0,by field_simp;ring⟩
  exact ⟨0,2*t^2/(3*t^2-1),by rw [div_mul_cancel₀ _ h];ring⟩
lemma shift_signal (u:Data) (t x:ℝ):∃ᶠz in 𝓝 u,H z t=H u t ∧ score z=score u ∧ signal z 0≠x:=by
  rcases eq_or_ne (signal u 0) x with h|h
  swap;intro hn;exact hn.self_of_nhds ⟨rfl,rfl,h⟩
  obtain ⟨X,Y,hi⟩:=tilt t
  let G:=slide u ((X,Y),(-X,Y/2-1))
  have he:G 0=u:=by simp [G,slide]
  have hc:Tendsto G (𝓝[>] 0) (𝓝 u):=he ▸ (cont_slide.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hc.frequently;apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  refine ⟨?_,?_,?_⟩
  · simp [G,slide,H,P,R,a,b,c,d];linear_combination y*hi
  · simp [G,slide,score,a,c];ring
  rw [←h];intro he;simp [signal,G,slide,b,d] at he
  linarith only [he,show 0<y from hy]
lemma Pennant.sprint (h:Pennant f (u,t)) (ho:Solo f) (hi:H u t=0)
    (he:0<r) (hy:score u+r*span t=0) (hx:signal u 0≠2*t*r)
    (hb:∀v,dist v u≤2*(-score u) → Open v ∧ a v≠0):
    Crest f (slide u (one t) r):=by
  let G:=fun s:ℝ=>(slide u (one t) s,t)
  have hz:G 0=(u,t):=by simp [G,slide]
  have ha (s:ℝ) (hs:s∈Icc 0 r):Fly G s:=by
    have hg:dist (G s).1 u≤2*(-score u):=by
      change dist (u+s • one t) u≤_
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      linarith only [mul_le_mul_of_nonneg_left (one_size t) hs.1,mul_le_mul_of_nonneg_right hs.2 (span_pos t).le,hy]
    obtain ⟨hl,hn⟩:=hb _ hg
    have hd:HasDerivAt (slide u (one t)) (one t) s:=
      (((hasDerivAt_id' s).smul_const (one t)).const_add u).congr_deriv (one_smul ..)
    exact ⟨hd.continuousAt.prodMk continuousAt_const,hl,hn,one_H.trans hi,_,_,hd,one_bolt⟩
  have hh (s:ℝ) (hs:s∈Ico 0 r):score (G s).1<0:=by
    change score (slide u (one t) s)<0
    rw [one_score];linarith only [hy,mul_lt_mul_of_pos_right hs.2 (span_pos t)]
  exact ((show Pennant f (G 0) from hz.symm ▸ h).fly ho he ha hh (one_score.trans hy)).2
    (one_signal.trans_ne (sub_ne_zero.mpr hx))
theorem Quench.crest (h:Quench f u) (ho:Solo f):∃z,Crest f z:=by
  have hc:Continuous a:=by unfold a;fun_prop
  obtain ⟨R,hR,he⟩:=Metric.mem_nhds_iff.mp (h.1.near.and (hc.continuousAt.eventually_ne h.2.1))
  have hv:Continuous (fun v:Data=>dist v u+2*(-score v)):=by unfold score a c;fun_prop
  have hr:dist u u+2*(-score u)<R:=by simpa [h.2.2.1]
  obtain ⟨v,hv',hk,hi⟩:=(h.2.2.2.and_eventually ((hv.continuousAt.eventually_lt_const hr).and (hc.continuousAt.eventually_ne h.2.1))).exists
  obtain ⟨t,ht,hk'⟩:=choose_key hv'.1 hi
  let r:= -score v/span t
  have hh:0<r:=div_pos (neg_pos.mpr hv'.2.1) (span_pos t)
  have hz:Pennant f (v,t):=⟨hv',fun _=>hk'⟩
  have hj:Continuous (fun z:Data=>(z,t)):=by fun_prop
  obtain ⟨w,⟨he₁,he₂,he₃⟩,hp,hq⟩:=((shift_signal v t (2*t*r)).and_eventually (((hj.tendsto v).eventually (hz.near ho)).and
    (hv.continuousAt.eventually_lt_const hk))).exists
  have hy:score w+r*span t=0:=by rw [he₂,show r*span t= -score v from div_mul_cancel₀ _ (span_pos t).ne'];ring
  refine ⟨_,hp.sprint ho (he₁.trans ht) hh hy he₃ (fun z hz=>he (Metric.mem_ball.mpr ?_))⟩
  linarith only [dist_triangle z w u,hz,hq]
end Data
end Chambers.Portico
