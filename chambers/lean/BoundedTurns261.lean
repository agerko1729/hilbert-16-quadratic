import Rising261

/-! Saddle connections on a directed circuit have bounded
oscillation across every radial pencil. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge
open FourCycles (Frame)

variable {B : Frame} {f : Coeff} {N : Network f} {A C : Space} {z : ℝ → Space}

def back (N : Network f) : Network ((-1:ℝ) • f) where
  knots := N.knots
  inhabit := N.inhabit
  go := by
    have h {a b} (e : Relation.TransGen (graphOn f N.knots) a b) :
        Relation.TransGen (graphOn ((-1:ℝ) • f) N.knots) b a := by
      induction e with
      | single h => exact .single ⟨h.2.1,h.1,reverse_edge h.2.2⟩
      | tail h t ih => exact ih.head ⟨t.2.1,t.1,reverse_edge t.2.2⟩
    exact fun a ha b hb => h (N.go b hb a ha)

theorem reverse_track (h : N.Track A C z) : (back N).Track C A (fun t => z (-t)) := by
  have hx := Limit.reverse_solution h.orbit.solution
  have hm := hx.trajectory (s:=0) (by rw [smul_compact,neg_one_smul]; exact neg_ne_zero.mpr (h.orbit.moving _))
  exact ⟨⟨hm,h.stop.comp tendsto_neg_atBot_atTop,h.start.comp tendsto_neg_atTop_atBot⟩,h.right,h.left⟩

theorem distinct (h : N.Track A C z) {a b : ℝ} (hab : a < b) : z b ≠ z a := by
  intro he
  have hper := h.orbit.period_of_hit he
  have hc : IsCompact (range z) := by
    rw [← hper.image_Icc (sub_pos.mpr hab) 0]
    exact isCompact_Icc.image h.orbit.cont
  obtain ⟨t,ht⟩ := hc.isClosed.mem_of_tendsto h.stop (Eventually.of_forall (mem_range_self (f:=z)))
  exact h.orbit.moving t (ht.symm ▸ (N.isSaddle h.right).2.1)

def Peak.reverse {u : ℝ → ℝ} (P : Peak u) : Peak (fun t => -u (-t)) where
  a := -P.c
  b := -P.b
  c := -P.a
  ab := neg_lt_neg P.bc
  bc := neg_lt_neg P.ab
  left := by simp [P.right]
  mid := by simp [P.mid]
  right := by simp [P.left]
  pos t ht := neg_pos.mpr (P.neg _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  neg t ht := neg_neg_of_pos (P.pos _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  arrive := by
    obtain ⟨t,ht,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp P.depart
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_neg (show P.c<t from ht))] with r hr
    exact neg_neg_of_pos (h (show -r ∈ Ioo P.c t from ⟨by linarith [hr.2],by linarith [hr.1]⟩))
  depart := by
    obtain ⟨t,ht,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp P.arrive
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_neg (show t<P.a from ht))] with r hr
    exact neg_pos.mpr (h (show -r ∈ Ioo t P.a from ⟨by linarith [hr.2],by linarith [hr.1]⟩))

def Peak.congr {u w : ℝ → ℝ} (P : Peak u) (h : u = w) : Peak w :=
  ⟨P.a,P.b,P.c,P.ab,P.bc,by rw [← h,P.left],by rw [← h,P.mid],by rw [← h,P.right],
    by rw [← h]; exact P.pos,by rw [← h]; exact P.neg,by rw [← h]; exact P.arrive,
    by rw [← h]; exact P.depart⟩

theorem no_peak (hb : ang f B.v = 0) (hz : N.Track A C z) (hw : ∀ t, 0 < (z t).2)
    (hn : ∃ a b, H B (z a) ≠ H B (z b)) (P : Peak (R B f ∘ z)) : False := by
  rcases lt_trichotomy (H B (z P.a)) (H B (z P.c)) with h|h|h
  · exact no_rising hb hz hw P h
  · have e₁ := rewind hb (hz.orbit.mem P.a) (hw P.a) (regular_turn hb hz.orbit hw hn P.left)
    have e₂ := rewind hb (hz.orbit.mem P.c) (hw P.c) (regular_turn hb hz.orbit hw hn P.right)
    rw [h,show R B f (z P.a) = 0 from P.left] at e₁
    rw [show R B f (z P.c) = 0 from P.right] at e₂
    exact distinct hz (P.ab.trans P.bc) (e₂.symm.trans e₁)
  · have hb' : ang ((-1:ℝ) • f) B.v = 0 := by rw [smul_ang,hb,mul_zero]
    have hr : (fun t => -(R B f ∘ z) (-t)) = R B ((-1:ℝ) • f) ∘ (fun t => z (-t)) := by
      funext t
      simp only [comp_apply,R,vel,smul_hom,Frame.y,FourCycles.wedge,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul]
      ring
    apply no_rising hb' (reverse_track hz) (fun t => hw (-t)) (P.reverse.congr hr)
    simpa [Peak.congr,Peak.reverse] using h

def Zig (y : ℝ → ℝ) : Prop := ∃ a b c d e : ℝ,
  a < b ∧ b < c ∧ c < d ∧ d < e ∧ y b < y a ∧ y b < y c ∧ y d < y c ∧ y d < y e

theorem no_zig (hb : ang f B.v = 0) (hz : N.Track A C z) (hw : ∀ t, 0 < (z t).2) :
    ¬Zig (H B ∘ z) := by
  let y := H B ∘ z
  let u := R B f ∘ z
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t =>
    (R_cont (hw t)).comp hz.orbit.cont.continuousAt
  have hy : Differentiable ℝ y := fun t => (H_rate hz.orbit B (hw t)).differentiableAt
  have hD (t) : deriv y t = (z t).2 * u t := (H_rate hz.orbit B (hw t)).deriv
  have neg {a b : ℝ} (h : a < b) (he : y b < y a) : ∃ t ∈ Ioo a b, u t < 0 := by
    obtain ⟨t,ht,he'⟩ := exists_deriv_eq_slope y h hy.continuous.continuousOn hy.differentiableOn
    rw [hD] at he'
    exact ⟨t,ht,neg_of_mul_neg_right (he'.trans_lt (div_neg_of_neg_of_pos
      (sub_neg.mpr he) (sub_pos.mpr h))) (hw t).le⟩
  have pos {a b : ℝ} (h : a < b) (he : y a < y b) : ∃ t ∈ Ioo a b, 0 < u t := by
    obtain ⟨t,ht,he'⟩ := exists_deriv_eq_slope y h hy.continuous.continuousOn hy.differentiableOn
    rw [hD] at he'
    exact ⟨t,ht,pos_of_mul_pos_right (he'.symm ▸ div_pos (sub_pos.mpr he) (sub_pos.mpr h)) (hw t).le⟩
  rintro ⟨a,b,c,d,e,hab,hbc,hcd,hde,h₁,h₂,h₃,h₄⟩
  have hn : ∃ a b, H B (z a) ≠ H B (z b) := ⟨b,a,h₁.ne⟩
  obtain ⟨p,hp,hp'⟩ := neg hab h₁
  obtain ⟨q,hq,hq'⟩ := pos hbc h₂
  obtain ⟨r,hr,hr'⟩ := neg hcd h₃
  obtain ⟨s,hs,hs'⟩ := pos hde h₄
  obtain ⟨P⟩ := has_peak hu (fun _ => simple_turn hb hz.orbit hw hn)
    (hp.2.trans hq.1) (hq.2.trans hr.1) (hr.2.trans hs.1) hp' hq' hr' hs'
  exact no_peak hb hz hw hn P

end Chambers.Ridge
