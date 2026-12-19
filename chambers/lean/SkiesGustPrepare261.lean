import SkiesGustAnchor261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {e:Bool} {d:ℝ} {w:Data} {f:Coeff}
open Gust
theorem partial_slide (h:Candidate d w):
    ∀ᶠt in 𝓝 (0:ℝ), Candidate d (slide w t) ∧ JoinedIn U w.f (slide w t).f:=by
  have hx:(slide w 0).Roots:=by rw [slide_zero];exact h.1.h
  have hc:=slide_smooth w 0
  have he:∀ᶠu in 𝓝 (0:ℝ),JoinedIn U w.f (slide w u).f:=
    (hc.ct hx).fst.eventually (by dsimp only;rw [slide_zero];exact joined_close h.1.regular)
  have ht:ContinuousAt (fun u=>d*rate (slide w u)) 0:=continuousAt_const.mul (smooth_rate hc)
  have ha:∀ᶠu in 𝓝 (0:ℝ),w.B<w.A+u:=
    (continuousAt_const.add continuousAt_id).eventually_const_lt (by simpa using h.1.h.hA)
  filter_upwards [he,h.1.near hc slide_zero,ha,ht.eventually_const_lt (show 0<d*rate (slide w 0) by rw [slide_zero];exact h.2)] with u he hv hu ht
  exact ⟨⟨hv ⟨h.1.h.k,hu,h.1.h.hB,h.1.h.hC,h.1.h.v⟩,ht⟩,he⟩
theorem overwrite (h:Candidate d w) (ht:0≤d*eve w):
    ∃v,Candidate d v ∧ 0<d*eve v ∧ JoinedIn U w.f v.f:=by
  obtain ⟨t,ht',hv,hj⟩:=((detunes d (left_ne_zero_of_mul h.2.ne')).and_eventually (partial_slide h)).exists
  refine ⟨_,hv,?_,hj⟩
  rw [slide_eve]
  linarith only [ht,mul_neg_of_neg_of_pos ht' (mul_pos h.1.h.posK h.1.h.hC)]
theorem final_slide (h:Candidate d w) (ht:0<d*eve w):
    ∃v,Candidate d v ∧ 0<d*eve v ∧ ell v≠0 ∧ JoinedIn U w.f v.f:=by
  by_cases he:ell w=0
  swap;exact ⟨w,h,ht,he,JoinedIn.refl h.1.regular⟩
  have hc:ContinuousAt (fun u=>d*eve (slide w u)) 0:=continuousAt_const.mul (open_eve (slide_smooth _ _))
  have hh:∀ᶠu in 𝓝 (0:ℝ),0<d*eve (slide w u):=hc.eventually_const_lt (by dsimp only;rwa [slide_zero])
  have hj:=hh.and (partial_slide h)
  have hd:Tendsto (fun t:ℝ=> -t) (𝓝 0) (𝓝 0):=by simpa using continuous_neg.tendsto (0:ℝ)
  have hp:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩:=(hp.and ((hj.and (hd.eventually hj)).filter_mono nhdsWithin_le_nhds)).exists
  by_cases hv:ell (slide w t)=0
  · have ha:=slide_ell h.1.h h.1.hu ht.ne'
    rw [he,hv,mul_zero,zero_add] at ha
    exact ⟨_,h₂.2.1,h₂.1,ha.ne,h₂.2.2⟩
  exact ⟨_,h₁.2.1,h₁.1,hv,h₁.2.2⟩
theorem prepare (h:Candidate (dir e) w):
    ∃v,Candidate (dir e) v ∧ 0<dir e*eve v ∧ ell v≠0 ∧ JoinedIn U w.f v.f:=by
  obtain ⟨a,ha,ht,h₁⟩:=adjust h
  obtain ⟨b,hb,ht,h₂⟩:=overwrite ha ht
  obtain ⟨c,hc,ht,he,h₃⟩:=final_slide hb ht
  exact ⟨_,hc,ht,he,(h₁.trans h₂).trans h₃⟩
end Chambers.Skies.Median.Coast.Wave.Tide