/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import StrongFold261
import FourCycles.HyperbolicSection

/-! A neutral under a terminal test is the only surrounding
    periodic image, without an isolation hypothesis. The construction
    of the ray section is adapted from FourCycles.DoubleRotation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Perko.Chart
variable {c : Chart} {a : Plane} {x : ℝ} {G : Orbit}
theorem ray_at (he : c.field.eval a=0) (ha : 0<a.2) (hx : 0<x)
    (hG : c.field.PeriodicOrbit G) (hM : launch a x ∈ G)
    (hh : c.field.FirstHit (markRay a) (launch a x) (launch a x)) :
    ReturnAt c.field G (rayReturn c.field a) x := by
  have hna : (c.field.eval (launch a x)).2 ≠ 0 := by rw [launch_vertical he]; positivity
  have hf := rayReturn_eq hx hh
  obtain ⟨hc,hr⟩ := rayReturn_regular he hx hx hna hna hh
  obtain ⟨Γ,hΓ,hΓ'⟩ := hh.periodic ⟨x,hx,rfl⟩
  have hm : launch a x ∈ Γ ∩ markRay a := by rw [hΓ']; exact mem_singleton _
  have hpos : x ∈ Ioo 0 (x+1) := ⟨hx,lt_add_one _⟩
  have H : ReturnAt c.field Γ (rayReturn c.field a) x := by
    refine ⟨hΓ,hf,hc.contDiffAt,launch a,0,x+1,hpos,hm.1,
      ((launch_analytic a).of_le le_top).contDiffOn,(launch_injective a).injOn,?_,?_⟩
    · rw [(launch_deriv _ _).deriv]
      simpa [wedge] using hna
    have hval : rayReturn c.field a x ∈ Ioo 0 (x+1) := by rw [hf]; exact hpos
    filter_upwards [hr,hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hval)] with y hy hb
    obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := hy.2
    exact ⟨hb,T,hT,z,h₀,h₁,hode,fun t ht h => hno t ht (image_mono Ioo_subset_Ioi_self h)⟩
  rwa [hΓ.eq_of_mem hG hm.1 hM] at H

theorem selfHit (he : c.field.eval a=0) (hx : 0<x) (hG : c.field.PeriodicOrbit G)
    (hs : Surrounds G a) (hm : launch a x ∈ G) :
    c.field.FirstHit (markRay a) (launch a x) (launch a x) := by
  have hh := (Confinement.disk_return hG hs he c.hor_T hx hm x ⟨hx,le_rfl⟩).hit
  rwa [Confinement.periodic_fixed hG hs he c.hor_T hx hm] at hh

end FourCycles.Perko.Chart

namespace ChamberInputs
open FourCycles FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {b x s : ℝ} {G H : Orbit}
  {P : ℝ → ℝ} {r : ℝ}

theorem terminal_unique (he : p.field.eval a=0) (ha : 0<a.2) (w : Deformation p a)
    (h : w.terminalTest s b) (hs : s≠0) (hb : 0<b)
    (hg : p.field.PeriodicOrbit G) (hm : Surrounds G a) (hr : ReturnAt p.field G P r) (hn : deriv P r=1)
    (hh : p.field.PeriodicOrbit H) (hk : Surrounds H a) : G=H := by
  obtain ⟨z,hz,hz',⟨T,hT,ht⟩,rfl⟩ := hg
  let L : Loop p.field := ⟨z,hz,hz',T,hT,ht⟩
  obtain ⟨v,hv,hv',⟨S,hS,hu⟩,rfl⟩ := hh
  let M : Loop p.field := ⟨v,hv,hv',S,hS,hu⟩
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨v,hv,hv',⟨S,hS,hu⟩,rfl⟩
  obtain ⟨l⟩ := NestAnnulus.radius L p.chart.hor_T he hm
  obtain ⟨m⟩ := NestAnnulus.radius M p.chart.hor_T he hk
  have hv := Perko.Chart.ray_at he ha l.pos hr.1 l.hit (Perko.Chart.selfHit he l.pos hr.1 hm l.hit)
  have hd : deriv (rayReturn p.field a) l.r=1 := (hv.deriv_eq hr).trans hn
  rcases lt_trichotomy l.r m.r with hl|hl|hl
  · let B : Band p a := ⟨L,M,hm,hk,l,m,hl,he,ha⟩
    have hd' : 0 < s*(deriv (rayReturn p.field a) l.r-1) := w.inner_expands B hs hb h
    rw [hd,sub_self,mul_zero] at hd'
    exact (lt_irrefl _ hd').elim
  · exact hr.1.eq_of_mem hM l.hit (hl.symm ▸ m.hit)
  let B : Band p a := ⟨M,L,hk,hm,m,l,hl,he,ha⟩
  have hd' : s*(deriv (rayReturn p.field a) l.r-1) < 0 := w.outer_contracts B hs hb.le h
  rw [hd,sub_self,mul_zero] at hd'
  exact (lt_irrefl _ hd').elim

/-- The same ray point witnesses displacement, tangency, curvature,
    and uniqueness among all surrounding periodic images. -/
theorem strong_fold (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval a = 0) (hy : 0 < a.2) (htr : p.field.trace a ≠ 0)
    (hs : Surrounds G a) (hr : ReturnAt p.field G P r) (hn : deriv P r=1) :
    ∃ x > 0, launch a x ∈ G ∧ SelfHit p.field a x ∧ deriv (rayReturn p.field a) x=1 ∧
      iteratedDeriv 2 (rayReturn p.field a) x < 0 ∧
      ∀ H, p.field.PeriodicOrbit H → Surrounds H a → G=H := by
  obtain ⟨z,hz,hz',⟨T,hT,ht⟩,e⟩ := hr.1
  let L : Loop p.field := ⟨z,hz,hz',T,hT,ht⟩
  obtain ⟨l⟩ := NestAnnulus.radius L p.chart.hor_T he (e.symm ▸ hs)
  have hM : launch a l.r ∈ G := e ▸ l.hit
  have hh := Perko.Chart.selfHit he l.pos hr.1 hs hM
  have hd := ((Perko.Chart.ray_at he hy l.pos hr.1 hM hh).deriv_eq hr).trans hn
  obtain ⟨w,b,hb,hw⟩ := one_double_test hp hq hl he hy htr l.pos hh hd
  exact ⟨l.r,l.pos,hM,hh,hd,one_double_neutral hp hq hl he hy htr l.pos hh hd,
    fun _ => terminal_unique he hy w hw one_ne_zero hb hr.1 hs hr hn⟩

end ChamberInputs
