import Sites261

/-! The diagonal jets of the simultaneous equations from the
one-sided physical displacement on the Lyapunov strata. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder origin turnTime freq)
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode order Form)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {H : Signed (field f) p}

def jet (H : Signed (field f) p) (w : Mark) (i : ℕ) :=
  coeff i (fun r => Signed.gap H (data w,r))

theorem jet_lyap (H : Signed (field f) p) :
    ∀ᶠ w in 𝓝 (f,p), ∀ n (P : LyapOrder (field w.1) w.2 n),
      vel w.1 w.2=0 → ZeroTrace (field w.1) w.2 → ∀ i ≤ n,
        jet H w i = (0:ℝ)^(n-i) * (turnTime (field w.1) w.2 * P.c / P.K (0,1)) := by
  obtain ⟨r,hr,hnear⟩ := FourCycles.Confinement.prod_radius (Signed.physical H)
  have ht : Tendsto (fun w : Mark => (data w,(0:ℝ))) (𝓝 (f,p)) (𝓝 (origin (field f) p)) :=
    (params.prodMk continuous_const).tendsto (f,p)
  filter_upwards [ht.eventually (Signed.gap_analytic H).eventually_analyticAt,
    (params.tendsto (f,p)).eventually hnear] with w ha hh n P he h i hi
  have he' := (field_eval _ _).trans he
  obtain ⟨g,hg,heq,hδ⟩ := P.displacement h he'
  rw [←heq]
  refine coeff_eq hi (ha.comp (analyticAt_const.prod analyticAt_id)) hg ?_
  filter_upwards [hδ,Ioo_mem_nhdsGT hr] with t hδ ht
  have hp := hh t (by simpa [abs_of_pos ht.1] using ht.2) ht.1 he'
  change FourCycles.rayReturn (field w.1) w.2 t - t = t * Signed.gap H (data w,t) at hp
  rw [hδ,pow_succ'] at hp
  exact (mul_left_cancel₀ ht.1.ne' (hp.symm.trans (mul_assoc _ _ _)))

theorem chart_base (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) : chart B m ((f,p),0)=0 := by
  funext i
  rw [chart_coeff,guide_self (w:=(f,p)) he]
  change jet H (f,p) (2*i.val)=0
  rw [(jet_lyap H).self_of_nhds _ P he h _ (by omega),zero_pow (by omega),zero_mul]

theorem rem_base (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) :
    rem (front H m) (site m) (partner B m) m (((f,p),0),0) =
      turnTime (field f) p * P.c / P.K (0,1) := by
  have eq := diagonal (f:=front H m) (k:=m) (fun i _ => site_nil m i (f,p))
    (fun i _ => partner_nil B m i (f,p))
  have heq := congrFun eq 0
  change _ = coeff (2*m) (fun r => Signed.gap H (data (guide (f,p)),r)) at heq
  rw [guide_self (w:=(f,p)) he] at heq
  have hv := (jet_lyap H).self_of_nhds _ P he h _ le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at hv
  exact heq.trans hv

def pref (w : Mark) (n : ℕ) := turnTime (field w.1) w.2 * (freq (field w.1) w.2 / freq (field w.1) w.2 ^ n)

theorem pref_pos (w : Mark) (n : ℕ) (h : ZeroTrace (field w.1) w.2) : 0 < pref w n :=
  mul_pos h.Tpos (div_pos h.wpos (pow_pos h.wpos _))

theorem jet_form (H : Signed (field f) p) :
    ∀ᶠ w in 𝓝 (f,p), ∀ n c d, Form (mode (field w.1) w.2) n c d →
      d ≠ 0 → vel w.1 w.2=0 → ZeroTrace (field w.1) w.2 → ∀ i ≤ n-2,
        jet H w i = (0:ℝ)^(n-2-i) * (pref w (n-2) * d) := by
  filter_upwards [jet_lyap H] with w hw n c d J hd he ht i hi
  have heq := hw _ (order ht J hd) he ht i hi
  simpa [order,J.k0,pref,mul_assoc] using heq

end Chambers.Hopf
