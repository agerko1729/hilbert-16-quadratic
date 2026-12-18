import OvalOne261
import FourCycles.DoublePerko

/-! In the high wing of the two-positive-root chart the directed
    test remains valid all the way to zero trace. -/
open Set FourCycles
noncomputable section
namespace ChamberInputs
open FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {x : ℝ}

theorem positive_high (hp : p.regular) (hq : 0<p.q) (hQ : p.q<1) (hl : p.L<0)
    (he : p.field.eval a=0) (hy : 0<a.2) (ht : p.field.trace a<0)
    (g : Graph p a.2) : p.K<a.2 := by
  by_contra! he'
  have hv := Other.trace hp he hy
  have h₁ : a.2<1 := by
    by_contra! hh
    apply ht.not_ge
    rw [hv]
    apply div_nonneg _ hy.le
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) (sub_nonpos.mpr he'))
  exact (g.low_obstruction hp hq hQ h₁).2.2.not_ge hl.le

theorem positive_motion (hp : p.regular) (hq : 0<p.q) (hQ : p.q<1) (hl : p.L<0)
    (he : p.field.eval a=0) (hm : p.K<a.2)
    (hx : 0<x) (hh : SelfHit p.field a x) (hd : 1≤deriv (rayReturn p.field a) x) :
    0<p.reach a.2 ∧ (twistMotion p a).terminalTest 1 (p.reach a.2) := by
  have hs := (p.reach_bound hp hm.le).1
  have hc := rotate_high hp he hm (fun _ ht w =>
    positive_hit crossed_neutral (p.twist_regular w hp) hq hQ (p.twist_negative w hq ht hl))
  have ha := hc 0 ⟨le_rfl,hs⟩ x hx
  rw [twist_zero] at ha
  exact ⟨(ha hh hd).1,forward_terminal (twistMotion p a) hs hc⟩

theorem positive_contact {G : Set Plane} {P : ℝ → ℝ} {r : ℝ}
    (hp : p.regular) (hq : 0<p.q) (hQ : p.q<1) (hl : p.L<0)
    (he : p.field.eval a=0) (hy : 0<a.2) (ht : p.field.trace a<0)
    (hs : Surrounds G a) (hr : ReturnAt p.field G P r) (hn : deriv P r=1)
    (hx : 0<x) (hm : launch a x∈G) :
    iteratedDeriv 2 (rayReturn p.field a) x<0 ∧
      ∀ H, p.field.PeriodicOrbit H → Surrounds H a → G=H := by
  have hh := Perko.Chart.selfHit he hx hr.1 hs hm
  have hd := ((Perko.Chart.ray_at he hy hx hr.1 hm hh).deriv_eq hr).trans hn
  obtain ⟨_,g,_,_⟩ := graph_of_hit hp he hy hx hh
  have hv := positive_high hp hq hQ hl he hy ht g
  obtain ⟨hb,hw⟩ := positive_motion hp hq hQ hl he hv hx hh hd.ge
  exact ⟨(positive_hit crossed_neutral hp hq hQ hl he hv.le hx hh hd.ge).2 hd,
    fun _ => terminal_unique he hy (twistMotion p a) hw one_ne_zero hb hr.1 hs hr hn⟩
end ChamberInputs
