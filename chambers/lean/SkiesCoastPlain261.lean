import SkiesCoastEven261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ} {n:ℕ}

def slide (w:Data) (t:ℝ):={w with A:=w.A+t}
theorem slide_zero : slide w 0=w:=by simp [slide]
theorem slide_smooth (w:Data) (t:ℝ):Data.Smooth (slide w) t:=by
  constructor <;>unfold slide <;>fun_prop
theorem slide_eve (w:Data) (t:ℝ):eve (slide w t)=eve w-w.k*w.C*t:=by
  simp only [eve_m,rise,Data.D,slide];ring
theorem slide_ell (h:w.Roots) (hu:test w<0) (ht:t≠0):
    ell (slide w t)+ell (slide w (-t))<2*ell w:=by
  let c:=w.C*b w-test w*u w
  have hc:0<c:=sub_pos.mpr ((mul_neg_of_neg_of_pos hu (posU h)).trans (mul_pos h.hC (posB h)))
  have he:ell (slide w t)+ell (slide w (-t))=2*ell w-2*t^2*(w.k/rise w)*c:=by
    unfold ell balance span split rise Data.D slide c b u test;ring
  rw [he]
  exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ht))
    (div_pos h.posK (rise_pos h))) hc)
theorem normal (h:Backing n s w) (hn:0<n):
    ∃z,Backing n s z ∧ Plain z ∧ Level z ∧ JoinedIn U w.f z.f:=by
  have hv:∀ᶠ t in 𝓝 (0:ℝ),t≠0→eve (slide w t)≠0:=by
    by_cases he:eve w=0
    · exact Eventually.of_forall (fun t ht=>by
        rw [slide_eve,he,zero_sub];exact neg_ne_zero.mpr (mul_ne_zero (mul_pos h.1.h.posK h.1.h.hC).ne' ht))
    exact ((open_eve (slide_smooth w 0)).eventually_ne (by rwa [slide_zero])).mono (fun _ ht _=>ht)
  have h₀:(slide w 0).Roots:=by rw [slide_zero];exact h.1.h
  have he:∀ᶠ t in 𝓝 (0:ℝ),ell w≠0→ell (slide w t)≠0:=by
    by_cases hh:ell w=0
    · exact Eventually.of_forall (fun _ ht=>(ht hh).elim)
    exact ((open_ell (slide_smooth w 0) h₀).eventually_ne (by rwa [slide_zero])).mono (fun _ ht _=>ht)
  have ha:∀ᶠ t in 𝓝 (0:ℝ),w.B<w.A+t:=
    (continuousAt_const.add continuousAt_id).eventually_const_lt (by simpa using h.1.h.hA)
  have hb:=ha.and ((h.1.kept hn (slide_smooth w 0) slide_zero).and (he.and hv))
  have hd:Tendsto (fun t:ℝ=> -t) (𝓝 0) (𝓝 0):=by simpa using continuous_neg.tendsto (0:ℝ)
  have hp:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩:=(hp.and ((hb.and (hd.eventually hb)).filter_mono nhdsWithin_le_nhds)).exists
  have hh:ell (slide w t)≠0 ∨ ell (slide w (-t))≠0:=by
    by_cases hh:ell w=0
    · by_contra! he
      have hc:=slide_ell h.1.h h.2.1 ht.ne'
      rw [he.1,he.2,hh,zero_add,mul_zero] at hc;exact hc.false
    exact .inl (h₁.2.2.1 hh)
  have h' {u:ℝ} (hu:u≠0) (hv:w.B<w.A+u) (hp:Plain (slide w u))
      (hj:(slide w u).Roots→Hub n (slide w u) ∧ JoinedIn U w.f (slide w u).f ∧
        0<tr w.f w.q*tr (slide w u).f (slide w u).q):
      ∃z,Backing n s z ∧ Plain z ∧ Level z ∧ JoinedIn U w.f z.f:=by
    obtain ⟨hk,hj,hs⟩:=hj ⟨h.1.h.k,hv,h.1.h.hB,h.1.h.hC,h.1.h.v⟩
    have ht:0<s*tr (slide w u).f (slide w u).q:=by
      apply pos_of_mul_pos_left _ (sq_nonneg (tr w.f w.q))
      nlinarith only [mul_pos h.2.2 hs]
    obtain ⟨z,hz,h₁,h₂,h₃⟩:=regular_even (w:=slide w u) ⟨hk,h.2.1,ht⟩ hn hp
    exact ⟨z,hz,h₁,h₂,hj.trans h₃⟩
  exact hh.elim (fun he=>h' ht.ne' h₁.1 ⟨he,h₁.2.2.2 ht.ne'⟩ h₁.2.1)
    (fun he=>h' (neg_ne_zero.mpr ht.ne') h₂.1 ⟨he,h₂.2.2.2 (neg_ne_zero.mpr ht.ne')⟩ h₂.2.1)
end Chambers.Skies.Median.Coast