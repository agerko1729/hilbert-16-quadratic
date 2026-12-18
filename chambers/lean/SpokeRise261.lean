import SpokeRoute261
import SecRise261

/-! Positivity of the trace of the active saddle suffices at the
    last parameter carrying a crossing. The other mark can be weak. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel Node.Elliptic
variable {a : Pair} {t E : ℝ}

private theorem h₀ : (1:ℝ)^2=1 := by norm_num

def rightWing (a : Pair) : Set Space := {p | (a.ρ-1)*p.2 ≤ p.1.1}
theorem closed_right (a : Pair) : IsClosed a.rightWing := isClosed_le (by fun_prop) (by fun_prop)

def Rises (a : Pair) (t : ℝ) :=
  ∀ p : Plane,vel (a.form (t-a.β)) p=0 → p.2≠0 → a.ρ≤p.1 → 0<tr (a.form (t-a.β)) p

variable (h : a.RailData) (ha : angularTag (a.form 0)=1)
include h ha

theorem RailData.fits (t : ℝ) : (h.route ha).Fits a.rightWing t := by
  rintro x K hk z ⟨p,hp,rfl⟩
  have hm := h.on_right h₀ hk.guard hk.periodic hp
  rw [one_mul] at hm
  have hz : 0<(Lift.up p).2 := by rw [Lift.height]; exact inv_pos.mpr (Lift.speed_pos _)
  change (a.ρ-1)*(Lift.up p).2 ≤ (Lift.up p).1.1
  apply (le_div_iff₀ hz).mp
  change a.ρ-1 ≤ (affine (Lift.up p)).1
  rw [Lift.affine_up];exact hm.le

theorem RailData.rising (ht : 0<t) (hs : a.Rises t) : Limit.Localized.Expands (a.turn t) a.rightWing := by
  rintro z hb hz
  obtain ⟨_,hi,hl,hw⟩ := h.turn_good t
  rcases hz.1.2.eq_or_lt with he|hu
  · have he : z=(z.1,0) := Prod.ext rfl he.symm
    rw [he] at hz
    exact (no_poles hi hl (hw.trans ha) _ hz).elim
  have he := (finite_zero hu.ne' hz.2.1).2
  have hh : 0<tr (a.turn t) (affine z) := by
    have hc := a.frame h₀ (t-a.β)
    obtain ⟨p,hp⟩ := surj_frame hc (affine z)
    have hh : a.ρ-1≤(affine z).1 := (le_div_iff₀ hu).mpr hb
    rw [hp] at hh he
    have hx : a.ρ≤p.1 := by
      simp [act,reflect] at hh
      linarith
    have hy := (frame_zeros hc p).mp he
    rw [hp,turn,(hc.eigenvalues _).1]
    by_cases hr : p.2=0
    · rcases sq_eq_one_iff.mp (a.axis h.good hy hr) with h₁|h₁
      · rw [show p=(1,0) from Prod.ext h₁ hr,a.axis_trace];exact ht
      have hl := a.width h.good (by norm_num : (-1:ℝ)^2=1)
      linarith
    exact hs p hy hr hx
  have hv : radial (a.turn t) z=0 := by
    have hx := congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hu.ne')
  rw [Return.divS_affine _ hu.ne',hv,mul_zero,sub_zero]
  exact mul_pos hu hh

theorem RailData.projection (ht : 0<E) (hs : a.Rises E)
    (he : E∈closure (h.route ha).seen) (he' : ∀t∈(h.route ha).seen,t≤E) :
    (h.route ha).Works := by
  let L := h.route ha
  by_contra hn
  have hp := h.rising ha ht hs
  have hf : ∀ᶠ t in 𝓝 E,L.Fits a.rightWing t := Eventually.of_forall (h.fits ha)
  have hi := h.turn_good E
  obtain ⟨x,hx,hfreq⟩ := Spoke.Route.at_boundary (L:=L) hi.1 hi.2.1 a.closed_right hp hf hn he
  have hne : ¬Limit.weak (a.turn E) (Lift.up (peg x)) := by
    intro hw
    have hz := (finite_zero hw.2.1.ne' hw.1.2).2
    rw [Lift.affine_up] at hz
    rcases hx.eq_or_lt with e|hy
    · have hr := hw.2.2.2
      rw [Lift.affine_up,←e,show peg 0=0 from rfl,a.turn_trace] at hr
      exact ht.ne' hr
    have hr := h.turn_up E x hy
    simp [spin,hz,wedge] at hr
  let pair := fun w : ℝ × ℝ => (L.F w.1,Lift.up (peg w.2))
  have hc : Continuous pair := (L.cont.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨z,T,hz,hp'⟩ := Limit.Localized.pointed_limit hi.1 hi.2.1 hp a.closed_right hne
    ((hc.tendsto (E,x)).frequently hfreq)
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp',Lift.affine_up]⟩
  have hh := (h.west hz.projects hx hm).2
  change tr (a.turn E) 0^2<4*det (a.turn E) 0 at hh
  rw [a.turn_trace,a.turn_index,←h.squared] at hh
  have hc : 0≤a.cap := Real.sqrt_nonneg _
  have htop : E<a.cap := by nlinarith only [hh,hc,ht]
  exact hn (Spoke.Route.projection (L:=L) ⟨ht,htop⟩ a.closed_right hp hf he he')

end Chambers.Twin.Pair