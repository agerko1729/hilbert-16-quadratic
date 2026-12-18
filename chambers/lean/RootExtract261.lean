import RootChain261

/-! Reading the diagonal equations from the first nonvanishing
coefficient. One-sided displacement estimates suffice. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.RootsChart
variable {X : Type} {f : X × ℝ → ℝ} {a b : ℕ → X → ℝ} {x : X} {m : ℕ}

def remove (g : ℝ → ℝ) := dslope g 0
def coeff (i : ℕ) (g : ℝ → ℝ) := (remove^[i] g) 0

theorem diagonal {k : ℕ} (ha : ∀ i < k, a i x=0) (hb : ∀ i < k, b i x=0) :
    (fun r => rem f a b k (x,r)) = remove^[2*k] (fun r => f (x,r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=((2*k)+1)+1 by omega,iterate_succ_apply',iterate_succ_apply']
    rw [←ih (fun _ hi => ha _ (Nat.lt_succ_of_lt hi)) (fun _ hi => hb _ (Nat.lt_succ_of_lt hi))]
    simp only [rem,cut,ha k (by omega),hb k (by omega),remove]

theorem as_coeff (ha : ∀ i < m, a i x=0) (hb : ∀ i < m, b i x=0) (i : Fin m) :
    equations m f a b x i = coeff (2*i.val) (fun r => f (x,r)) := by
  unfold equations coeff
  rw [ha _ i.isLt,←diagonal (fun j hj => ha j (hj.trans i.isLt)) (fun j hj => hb j (hj.trans i.isLt))]

theorem remove_analytic {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) : AnalyticAt ℝ (remove g) 0 := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

theorem coeff_eq {g v : ℝ → ℝ} {n i : ℕ} (hi : i ≤ n)
    (hg : AnalyticAt ℝ g 0) (hv : ContinuousAt v 0)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), g r = r^n*v r) :
    coeff i g = (0:ℝ)^(n-i)*v 0 := by
  induction i generalizing n g with
  | zero =>
    apply tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    have h : ContinuousAt (fun r => r^n*v r) 0 := (continuousAt_id.pow _).mul hv
    exact (h.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun r hr => hr.symm)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : ContinuousAt (fun r => r^(n+1)*v r) 0 := (continuousAt_id.pow _).mul hv
      have hz : g 0 = 0 := by
        have h' := tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
          ((h.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun r hr => hr.symm))
        simpa using h'
      have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), remove g r = r^n*v r := by
        filter_upwards [he,self_mem_nhdsWithin] with r hr hp
        rw [remove,dslope_of_ne _ hp.ne',slope_def_field,hz,hr,sub_zero,sub_zero,pow_succ]
        rw [mul_right_comm,mul_div_cancel_right₀ _ (show r ≠ 0 from hp.ne')]
      have hh := ih (Nat.le_of_succ_le_succ hi) (remove_analytic hg) ht
      simpa only [coeff,iterate_succ_apply,Nat.succ_sub_succ_eq_sub] using hh

end Chambers.RootsChart
