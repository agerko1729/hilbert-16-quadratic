import DuplexPlane261
import DuplexExclude261

/-! Exact tests for regularity away from the two marked
trace zeros, on the canonical algebraic parameter space. -/
open Set
noncomputable section
namespace Chambers.Dual.Tied
open ChamberDoublePlane
variable {a b c : ℝ}

theorem delta_eq (a b c : ℝ) : delta (F a b c)=K (a,b,c) := by
  simp [delta,Binary.delta,F,Double.secant,K];ring
theorem lead_eq (a b c : ℝ) : leadResultant (F a b c)=J (a,b,c) := by
  simp [leadResultant,Binary.resultant,F,Double.secant,J];ring

theorem regular (ha : 1<a) : ¬badInfinity (F a b c) ↔ J (a,b,c)≠0 ∧ K (a,b,c)≠0 := by
  rw [infinity_regular_iff,delta_eq,and_congr_left_iff]
  intro _
  constructor
  · intro hl he
    apply hl (b,a) (fun hh => (zero_lt_one.trans ha).ne' (congrArg Prod.snd hh))
    dsimp [J] at he
    ext <;> simp [F,Double.secant,hom]
    · ring
    linear_combination he
  intro hj
  exact (leading_polynomial _).mpr (.inl (by rwa [lead_eq]))

theorem square (a b c r : ℝ) :
    (2*(1-a)*r+(0+b))^2-E (a,b,c)=4*(1-a)*Double.poly a b c 0 r := by
  unfold E Double.poly;ring

theorem simple (ha : 1<a) (hj : J (a,b,c)≠0) :
    SimpleZeros (F a b c) ↔ E (a,b,c)≠0 := by
  constructor
  · intro hs he
    let r := b/(2*(a-1))
    have hn : a-1≠0 := (sub_pos.mpr ha).ne'
    have hh : 2*(1-a)*r+(0+b)=0 := by unfold r;field_simp;ring
    have ht : Double.poly a b c 0 r=0 := by
      have hv := square a b c r
      rw [hh,he] at hv
      exact (mul_eq_zero.mp (by linarith only [hv] : 4*(1-a)*Double.poly a b c 0 r=0)).resolve_left
        (by linarith only [ha])
    have hk : a*r-b≠0 := by
      intro hk
      apply hj
      have hv := ht
      unfold Double.poly at hv
      unfold J
      linear_combination a^2*hv - ((1-a)*a*r+b)*hk
    obtain ⟨hz,_,hd⟩ := Double.root a b c 0 ht hk
    exact hs _ hz (by rw [F,hd,hh,zero_div])
  intro he p hp
  rcases Double.solve _ _ _ _ _ hp with rfl|rfl|⟨r,hq,hn,rfl⟩
  · rw [F,(Double.origin _ _ _ _).2.2];exact one_ne_zero
  · rw [F,(Double.other _ _ _ _).2.2];exact (sub_pos.mpr ha).ne'
  rw [F,(Double.root a b c 0 hq hn).2.2]
  apply div_ne_zero _ hn
  intro hh
  have hv := square a b c r
  rw [hh,hq] at hv
  exact he (by linarith only [hv])

theorem conditions : (a,b,c)∈canonical ↔
    1<a ∧ b*(a-2*c)<0 ∧ ¬badInfinity (F a b c) ∧ SimpleZeros (F a b c) := by
  constructor
  · rintro ⟨ha,h,he,hj,hk⟩
    exact ⟨ha,by linarith only [h],(regular ha).mpr ⟨hj,hk⟩,(simple ha hj).mpr he⟩
  rintro ⟨ha,h,hi,hs⟩
  obtain ⟨hj,hk⟩ := (regular ha).mp hi
  exact ⟨ha,by linarith only [h],(simple ha hj).mp hs,hj,hk⟩

theorem entirety (h : (a,b,c)∈canonical) : Hopf.Dual (F a b c) 0 second := by
  obtain ⟨ha,ht,hi,hs⟩ := conditions.mp h
  exact dual_any ha ht hi hs
end Chambers.Dual.Tied
