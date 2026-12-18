import SkiesBlastStep261

/-! Finite chaining of the short comparison steps. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Skies.TiltStep
variable {w : Data} {T t δ : ℝ}

structure Room (w : Data) (T δ : ℝ) : Prop where
  ht : 1<T
  hd : 0<δ
  b : w.B<w.A/T^2
  west : ∀t∈Icc 1 T,w.PassL t
  east : ∀t∈Icc 1 T, ∀u∈Icc 1 T, ∀i∈Ioc 1 (1+δ),w.PassR t u i

theorem Room.base (a : Room w T δ) (h : w.Roots) (ht : t∈Icc 1 T) : w.B<w.A/t^2 := by
  have hp := zero_lt_one.trans_le ht.1
  exact a.b.trans_le (div_le_div_of_nonneg_left h.posA.le (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le ht.2 _))

theorem Room.earlier (a : Room w T δ) (h : w.Roots) (ht : t∈Ioc 1 T)
    (hx : 0<w.excess) (hd : 0<w.U₂ w.v) (hr : (w.bent t).Active) : w.Right := by
  have hs : t∈Icc 1 T := ⟨ht.1.le,ht.2⟩
  have he : ∀n:ℕ, ∀v∈Ioc (1:ℝ) t,v≤1+n*δ → (w.blast t v).Right := by
    intro n
    induction n with
    | zero =>
      intro v hv hh;simp only [Nat.cast_zero,zero_mul,add_zero] at hh
      exact (hv.1.not_ge hh).elim
    | succ n ih =>
      intro v hv hh
      let u := 1+(n:ℝ)*δ
      have hu : 1≤u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) a.hd.le)
      rcases le_or_gt v u with hy|hy
      · exact ih v hv hy
      have hU : (w.blast t u).Active := by
        rcases hu.eq_or_lt with he|he
        · rw [←he];exact hr
        exact .inl (ih u ⟨he,hy.le.trans hv.2⟩ le_rfl)
      have hi : v/u∈Ioc 1 (1+δ) := by
        have hp := zero_lt_one.trans_le hu
        refine ⟨(one_lt_div hp).mpr hy,(div_le_iff₀ hp).mpr ?_⟩
        rw [Nat.cast_succ] at hh
        have hz : v≤u+δ := by unfold u;linarith only [hh]
        linarith only [hz,mul_le_mul_of_nonneg_left hu a.hd.le]
      have hz := div_mul_cancel₀ v (zero_lt_one.trans_le hu).ne'
      have hV := h.blast_step ht.1.le (a.base h hs) hx hd hu hi.1
        (hz.trans_le hv.2) (a.east _ hs _ ⟨hu,hy.le.trans (hv.2.trans ht.2)⟩ _ hi) hU
      rwa [hz] at hV
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hv := he n t ⟨ht.1,le_rfl⟩ (by linarith only [(div_lt_iff₀ a.hd).mp hn])
  rw [w.end_blast t (zero_lt_one.trans ht.1).ne'] at hv
  exact h.east_earlier (h.price hx ht.1.le) hd hv

theorem Room.link (a : Room w T δ) (h : w.Roots) (he : w.Left) (hn : ¬w.Active)
    (hd : 0<w.U₂ w.v) : w.DualPath (w.bent T) := by
  obtain ⟨hx,hm⟩ := h.left_needs he
  have hp : 0<w.excess := add_pos hx (mul_pos h.posB h.hC)
  have hh {t : ℝ} (ht : t∈Icc 1 T) : (w.bent t).Roots := h.blast_root (a.base h ht) le_rfl
  have hs (t : ℝ) (ht : t∈Icc 1 T) : (w.bent t).target∈TraceWall.locus (-1) 1 := by
    rcases ht.1.eq_or_lt with ht'|ht'
    · rw [←ht',w.start_bent hm]
      exact h.west_safe he hd.le (fun N hN=>hn (.inr ⟨N,hN⟩))
    refine (hh ht).west_safe (h.blast_west ht' (a.base h ht) hp (a.west _ ht))
      (h.blast_trace hp ht.1 (a.base h ht) hd ⟨le_rfl,ht.1⟩).le ?_
    exact fun N hN=>hn (.inl (a.earlier h ⟨ht',ht.2⟩ hp hd (.inr ⟨N,hN⟩)))
  have hj := arc a.ht.le (fun t ht=>w.smooth_bent t (zero_lt_one.trans_le ht.1).ne') (fun _ ht=>hh ht) hs
  rwa [w.start_bent hm] at hj
end Chambers.Trine.Data