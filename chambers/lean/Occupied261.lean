import NestChange261
import Reflect261
import Slice261
import FourCycles.Disk
import FourCycles.Counting

/-! Every regular field with an isolated cycle reaches one of the
two normalized families up to reflection and time reversal. The
nest of the chosen equilibrium and the total count are preserved. -/
open Set Function
noncomputable section
namespace Chambers.Affine

variable {M : Matrix2} {f g : Coeff} {p u : Plane} {σ : ℝ}

def occupied (f : Coeff) (p : Plane) : Prop := ((field f).nest p).Nonempty

theorem occupied_iff {f : Coeff} {p : Plane} : occupied f p ↔ (sizes f p).2 ≠ 0 := by
  simp [occupied,sizes,Set.nonempty_iff_ne_empty]

theorem occupied_good (h : occupied f p) : p ∈ (field f).good :=
  (FourCycles.disk_marks _).subset_good h

theorem occupied_focus (h : occupied f p) : vel f p = 0 ∧ tr f p ^ 2 < 4 * det f p := by
  have hp := occupied_good h
  change (field f).eval p = 0 ∧ (field f).trace p ^ 2 < 4 * (field f).det p at hp
  simpa only [field_eval,field_trace,field_det] using hp

theorem occupied_trace (hf : f ∈ U) (hp : occupied f p) : tr f p ≠ 0 :=
  trace_ne_zero hf p (occupied_focus hp).1
    (by nlinarith only [(occupied_focus hp).2,sq_nonneg (tr f p)])

theorem occupied_axis (hp : occupied f p) : (jac f p).2.1 ≠ 0 := by
  have h := (occupied_focus hp).2
  rw [←trace_jac,←determinant_jac] at h
  intro he
  simp only [trace,determinant,wedge,he,mul_zero,sub_zero] at h
  nlinarith only [h,sq_nonneg ((jac f p).1.1 - (jac f p).2.2)]

theorem opposite {p q : Plane} (hp : occupied f p) (hq : occupied f q) (hn : p ≠ q) :
    (jac f p).1.2 * (jac f q).1.2 < 0 := by
  have ht := FourCycles.good_opposite (occupied_good hp) (occupied_good hq) hn
  unfold field FourCycles.Poly.dx at ht
  unfold jac
  linarith only [ht]

theorem unique_clockwise {p q : Plane} (hp : occupied f p) (hq : occupied f q)
    (hwp : CW f p) (hwq : CW f q) : p = q := by
  by_contra he
  have hc : (jac f p).1.2 < 0 := by simpa [wedge,act] using hwp (1,0) (by simp)
  have hd : (jac f q).1.2 < 0 := by simpa [wedge,act] using hwq (1,0) (by simp)
  exact (not_lt_of_ge (mul_pos_of_neg_of_neg hc hd).le) (opposite hp hq he)

theorem cycle_occupied (h : (field f).cycles.Nonempty) : ∃ p, occupied f p := by
  obtain ⟨Γ,hΓ⟩ := h
  obtain ⟨a,_,ha⟩ := (FourCycles.disk_marks _).cover hΓ
  exact ⟨a,Γ,ha⟩

def mirror2 : Matrix2 := ((1,0),(0,-1))
theorem mirror2_apply (p : Plane) : act mirror2 p = flipY p := by simp [act,mirror2,flipY]
theorem mirror_push (f : Coeff) : Pushes mirror2 0 f (reflect f) := by
  refine ⟨by norm_num [determinant,mirror2,wedge],fun z => ?_⟩
  simp only [ext_apply,smul_zero,add_zero,mirror2_apply,pairH,reflect_hom]

theorem sizes_reflect (f : Coeff) (p : Plane) : sizes f p = sizes (reflect f) (flipY p) := by
  simpa only [mirror2_apply,add_zero] using (mirror_push f).sizes_eq p

theorem sizes_neg (f : Coeff) (p : Plane) : sizes f p = sizes (-f) p := by
  simpa only [neg_one_smul] using sizes_scale (r := -1) (by norm_num) f p

theorem negate_trace (f : Coeff) (p : Plane) : tr (-f) p = -tr f p := by
  simpa only [neg_one_smul,neg_one_mul] using smul_tr (-1:ℝ) f p

theorem flip_axis (f : Coeff) (p : Plane) :
    (jac (reflect f) (flipY p)).2.1 = -(jac f p).2.1 := by
  simp [jac,reflect,flipY]
  ring

theorem sigma_neg (f : Coeff) : sigma (-f) = sigma f := by
  have he : delta (-f) = delta f := by simp [delta,Binary.delta]; ring
  have h₁ (g : Coeff) : angularTag g = if 0 < delta g then 3 else 1 := rfl
  rw [sigma,sigma,h₁,h₁,he]

theorem sigma_reflect (f : Coeff) : sigma (reflect f) = sigma f := by
  have he : delta (reflect f) = delta f := by simp [delta,Binary.delta,reflect]; ring
  have h₁ (g : Coeff) : angularTag g = if 0 < delta g then 3 else 1 := rfl
  rw [sigma,sigma,h₁,h₁,he]

/-- First bit reverses time and second reflects the phase plane. -/
def orient (b : Bool × Bool) (f : Coeff) : Coeff :=
  let g := if b.1 then -f else f
  if b.2 then reflect g else g

theorem orient_twice (b : Bool × Bool) (f : Coeff) : orient b (orient b f) = f := by
  rcases b with ⟨(_|_),(_|_)⟩ <;> simp [orient,reflect_neg,reflect_twice]

theorem orient_cont (b : Bool × Bool) : Continuous (orient b) := by
  rcases b with ⟨(_|_),(_|_)⟩
  · exact continuous_id
  · exact reflect_cont
  · exact continuous_neg
  · exact reflect_cont.comp continuous_neg

theorem orient_regular (b : Bool × Bool) (f : Coeff) : orient b f ∈ U ↔ f ∈ U := by
  rcases b with ⟨(_|_),(_|_)⟩ <;> simp [orient,neg_U,reflect_U]

theorem orient_sign (b : Bool × Bool) (f : Coeff) : sigma (orient b f) = sigma f := by
  rcases b with ⟨(_|_),(_|_)⟩ <;> simp [orient,sigma_neg,sigma_reflect]

theorem orient_joined (b : Bool × Bool) (h : JoinedIn U f g) :
    JoinedIn U (orient b f) (orient b g) :=
  (h.map (orient_cont b).continuousOn).mono (by
    rintro _ ⟨x,hx,rfl⟩
    exact (orient_regular b x).2 hx)

theorem orient_source (hf : f ∈ U) (hp : occupied f p) :
    ∃ b : Bool × Bool, ∃ q, 0 < tr (orient b f) q ∧ CW (orient b f) q ∧
      sizes f p = sizes (orient b f) q := by
  obtain ⟨a,ht,hs⟩ : ∃ a : Bool, let F := if a then -f else f
      0 < tr F p ∧ sizes f p = sizes F p := by
    rcases lt_or_gt_of_ne (occupied_trace hf hp) with h | h
    · exact ⟨true, by change 0 < tr (-f) p; rw [negate_trace]; exact neg_pos.mpr h,
        sizes_neg f p⟩
    · exact ⟨false,h,rfl⟩
  let F := if a then -f else f
  have hF : occupied F p := occupied_iff.2 (by rw [←hs]; exact occupied_iff.1 hp)
  rcases lt_or_gt_of_ne (occupied_axis hF) with h | h
  · have hR : occupied (reflect F) (flipY p) :=
      occupied_iff.2 (by rw [←sizes_reflect]; exact occupied_iff.1 hF)
    have htr : 0 < tr (reflect F) (flipY p) := by rwa [reflect_tr]
    have ha : 0 < (jac (reflect F) (flipY p)).2.1 := by rw [flip_axis]; exact neg_pos.mpr h
    exact ⟨(a,true),flipY p,htr,CW.of_focus (occupied_focus hR).2 ha,
      hs.trans (sizes_reflect F p)⟩
  · exact ⟨(a,false),p,ht,CW.of_focus (occupied_focus hF).2 h,hs⟩

/-- The exact reduction to the two families at the level of individual
fields with an occupied mark. The path need only avoid the discriminant. -/
theorem reach_family (hf : f ∈ U) (hp : occupied f p) :
    ∃ b : Bool × Bool, ∃ w : Parameters, 0 < w 1 ∧ w 2 < 0 ∧
      family (sigma f) w ∈ U ∧ occupied (family (sigma f) w) 0 ∧
      sizes f p = sizes (family (sigma f) w) 0 ∧
      JoinedIn U f (orient b (family (sigma f) w)) := by
  obtain ⟨b,q,htr,hcw,hs⟩ := orient_source hf hp
  have hocc : occupied (orient b f) q := occupied_iff.2 (by rw [←hs]; exact occupied_iff.1 hp)
  obtain ⟨w,hw,hv,_,hj,hn⟩ := normalize_sizes ((orient_regular b f).2 hf)
    (occupied_focus hocc).1 htr hcw
  rw [orient_sign] at hj hn
  have hmatch := hs.trans hn
  have hm := orient_joined b hj
  rw [orient_twice] at hm
  exact ⟨b,w,hw,hv,hj.target_mem,occupied_iff.2 (by rw [←hmatch]; exact occupied_iff.1 hp),
    hmatch,hm⟩

/-- Q can restrict the total count and the size of the marked nest. -/
def sourceFields (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) : Set Coeff :=
  {f | f ∈ U ∧ sigma f = s ∧ Centered f ∧ CW f 0 ∧ occupied f 0 ∧ Q (sizes f 0)}

theorem source_family (σ : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) : MarkedFamily (sourceFields σ Q) σ := by
  refine ⟨fun _ h => h.1,fun _ h => h.2.2.1,fun _ h => h.2.1,?_⟩
  rintro M hm f ⟨hf,hs,he,hcw,hp,hQ⟩
  have h := change_spec M 0 f hm.ne'
  have hj := joined_change hm 0 hf
  have ho := h.rotation hm hcw
  have hp' := h.sizes_eq 0
  simp only [act_zero,add_zero] at ho hp'
  refine ⟨hj.target_mem,(sigma_joined hj).symm.trans hs,h.centered he,ho,?_,?_⟩
  · exact occupied_iff.2 (by rw [←hp']; exact occupied_iff.1 hp)
  · rwa [←hp']

end Chambers.Affine
