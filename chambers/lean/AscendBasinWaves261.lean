import AscendSinkStack261
import AscendShelfRelease261

/-! Four alternating strict displacement signs
force exactly three roots with prescribed weak
slope inequalities. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p : Params} {m : Plane} {L I J R x : ℝ}

def δ (p : Params) (m : Plane) := Confinement.delta p.field m

structure Waves (p : Params) (m : Plane) (L I J R : ℝ) : Prop where
  zero : p.field.eval m=0
  pos : 0<m.2
  sink : p.field.trace m<0
  li : L<I
  ij : I<J
  jr : J<R
  ret : ∀ s∈Icc L R,HasRay p.field m s
  left : δ p m L<0
  up : 0<δ p m I
  down : δ p m J<0
  right : 0<δ p m R

namespace Waves
variable (w : Waves p m L I J R)
include w

theorem roots : ∃ s : Stack p m,s.l∈Ioo L I ∧ s.c∈Ioo I J ∧ s.r∈Ioo J R ∧
    0≤deriv (δ p m) s.l ∧ deriv (δ p m) s.c≤0 ∧ 0≤deriv (δ p m) s.r := by
  have ha (r : ℝ) (hr : r∈Icc L R) : AnalyticAt ℝ (δ p m) r :=
    ((w.ret _ hr).regular w.zero).1.sub analyticAt_id
  obtain ⟨l,hl,hl',h₁⟩ := find_cross true (f:=δ p m) w.li
    (fun r h => ha r ⟨h.1,h.2.trans (w.ij.trans w.jr).le⟩) ⟨w.left.le,w.up.le⟩
  obtain ⟨c,hc,hc',h₂⟩ := find_cross false (f:=δ p m) w.ij
    (fun r h => ha r ⟨w.li.le.trans h.1,h.2.trans w.jr.le⟩) ⟨w.up.le,w.down.le⟩
  obtain ⟨r,hr,hr',h₃⟩ := find_cross true (f:=δ p m) w.jr
    (fun r h => ha r ⟨(w.li.trans w.ij).le.trans h.1,h.2⟩) ⟨w.down.le,w.right.le⟩
  have hL : l∈Ioo L I := ⟨hl.1.lt_of_ne (fun e => w.left.ne (e.symm ▸ hl')),
    hl.2.lt_of_ne (fun e => w.up.ne' (e ▸ hl'))⟩
  have hC : c∈Ioo I J := ⟨hc.1.lt_of_ne (fun e => w.up.ne' (e.symm ▸ hc')),
    hc.2.lt_of_ne (fun e => w.down.ne (e ▸ hc'))⟩
  have hR : r∈Ioo J R := ⟨hr.1.lt_of_ne (fun e => w.down.ne (e.symm ▸ hr')),
    hr.2.lt_of_ne (fun e => w.right.ne' (e ▸ hr'))⟩
  let cr (r : ℝ) (hr : r∈Icc L R) (hz : δ p m r=0) : Cross p m r :=
    ⟨w.zero,w.pos,w.ret _ hr,sub_eq_zero.mp hz⟩
  refine ⟨⟨l,c,r,hL.2.trans hC.1,hC.2.trans hR.1,
    cr l ⟨hl.1,hl.2.trans (w.ij.trans w.jr).le⟩ hl',cr c ⟨w.li.le.trans hc.1,hc.2.trans w.jr.le⟩ hc',
    cr r ⟨(w.li.trans w.ij).le.trans hr.1,hr.2⟩ hr',w.sink.ne⟩,hL,hC,hR,h₁,h₂,h₃⟩

theorem locate (h : Cross p m x) :
    (x∈Ioo L I ∨ x∈Ioo J R) ∧ 0≤deriv (δ p m) x ∨ x∈Ioo I J ∧ deriv (δ p m) x≤0 := by
  obtain ⟨s,hl,hc,hr,h₁,h₂,h₃⟩ := w.roots
  rcases s.all ⟨h.ray,sub_eq_zero.mpr h.fix⟩ with he|he|he
  · exact .inl ⟨.inl (he.symm ▸ hl),he.symm ▸ h₁⟩
  · exact .inr ⟨he.symm ▸ hc,he.symm ▸ h₂⟩
  exact .inl ⟨.inr (he.symm ▸ hr),he.symm ▸ h₃⟩

theorem keeps {a : Base → Plane} (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p))
    (he : ∀ᶠ v in 𝓝 (base p),(fit p v).field.eval (a v)=0) :
    ∀ᶠ v in 𝓝 (base p),Waves (fit p v) (a v) L I J R := by
  have hh : ∀ s∈Icc L R,HasRay (fit p (base p)).field (a (base p)) s := by rw [original,ha];exact w.ret
  have h₀ : (fit p (base p)).field.eval (a (base p))=0 := by rw [original,ha];exact w.zero
  have hv (x : ℝ) (hx : x∈Icc L R) :
      Tendsto (fun v => δ (fit p v) (a v) x) (𝓝 (base p)) (𝓝 (δ p m x)) := by
    have hc := (fixed_ray hs (hh x hx) h₀).tendsto
    rw [original,ha] at hc
    exact hc
  have hg : ContinuousAt (fun v => (fit p v).field.trace (a v)) (base p) := by
    have ht := hs.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hs' : (fit p (base p)).field.trace (a (base p))<0 := by rw [original,ha];exact w.sink
  have hu := w.li.trans (w.ij.trans w.jr)
  filter_upwards [he,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ w.pos)),
    hg.eventually_mem (Iio_mem_nhds hs'),fixed_band hs hh h₀,
    (hv _ ⟨le_rfl,hu.le⟩).eventually (Iio_mem_nhds w.left),
    (hv _ ⟨w.li.le,(w.ij.trans w.jr).le⟩).eventually (Ioi_mem_nhds w.up),
    (hv _ ⟨(w.li.trans w.ij).le,w.jr.le⟩).eventually (Iio_mem_nhds w.down),
    (hv _ ⟨hu.le,le_rfl⟩).eventually (Ioi_mem_nhds w.right)] with v he hp ht hr h₁ h₂ h₃ h₄
  exact ⟨he,hp,ht,w.li,w.ij,w.jr,hr,h₁,h₂,h₃,h₄⟩

end Waves
end Chambers.Ascend.Basin