import AscendDuetStem261
import AscendShelfRelease261

/-! An exterior sign survives at a greatest ordinate.
    This permits a direct pressure argument without continuing
    individual folds or cusps. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles One.Stable
open WideLast (tail tail_le)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {r R : ℝ} (h : Horizon p m)
include h

theorem Horizon.collar : ∃R,0<R ∧ Stem p m R ∧ Free p m R ∧ 0<D p m R := by
  obtain ⟨R,hr,hs,hu,hd⟩ := h.still.collar h.limits
  refine ⟨R,hr,hs,hu,lt_of_le_of_ne ?_ hd.symm⟩
  obtain ⟨v,a,c,T,hv,ha,hc⟩ := h.near
  have hv' := hv.mono_left tail_le
  have ha' := ha.mono_left tail_le
  have hw := hv'.prodMk_nhds ha'
  obtain ⟨x,hx,hx'⟩ := h.tight hv' ha' (fun n => (hc n).cross)
  have hb : ∀ᶠ n in (tail:Filter ℕ),Span (fit p (v n)) (a n) (c n) R := by
    rcases hx' with ht|ht
    · filter_upwards [hw.eventually (hs.weak h.well ht.2)] with n hn
      exact (hn (hc n).cross.zero).part (hc n).cross.ray.pos
    have hy := ht.ray.pos
    filter_upwards [hw.eventually ((hs.part (half_pos hy)).near h.zero).2,
      hx.eventually (Ioi_mem_nhds (half_lt_self hy))] with n hn hu y hy
    exact hn y ⟨hu.le.trans hy.1,hy.2⟩
  have he := ((hs.part hr).near h.zero).1 R ⟨le_rfl,le_rfl⟩
  apply ge_of_tendsto (he.tendsto.comp hw)
  filter_upwards [hw.eventually (h.still.cut hr hu),hb] with n hn ht
  exact ((hc n).after hn ht).le

theorem Horizon.graph : ∃a : Base → Plane,a (base p)=m ∧ AnalyticAt ℝ a (base p) ∧
    ∀ᶠ x in 𝓝 (base p), (fit p x).field.eval (a x)=0 := by
  obtain ⟨a,h₀,ha,he,_⟩ := branch (p:=p) (v:=base p) h.toLargerSide.hp.2.2.2 h.well.upper h.zero h.well.positive
  exact ⟨a,h₀,ha,he⟩

omit h in
theorem born (w : Band p) (hb : 0≤p.β) (he : p.field.eval m=0) (hy : 0<m.2)
    (ht : 0<height p (base p)) (hr : r<R) (hv : Span p m r R) (h₀ : D p m r≤0)
    (h₁ : 0<D p m R) (hu : Free p m R) : ∃c,Bare p m c R := by
  have ha := (wide_alpha w.toLargerSide).mpr ht
  have hn : p.field.trace m≠0 := fun hh => ha.ne (wide_vertex w.toLargerSide he hy hh).2
  apply bare w hb he hy _ hr hv h₀ h₁ hu
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hr.le (span_cont he hv) ⟨h₀,h₁.le⟩
  have H : Cross p m x := ⟨he,hy,hv x hx,sub_eq_zero.mp hz⟩
  have hp := strong_orbit H.periodic he (Confinement.horiz p) hn H.surrounds
  rcases Params.sign_of_upper_mark w.toLargerSide.hp hy ⟨_,hp⟩ with hu|hu|hu
  · exact (ha.not_ge hu.2.le).elim
  · exact (hn hu.1).elim
  exact hu.1

def capH (p : Params) (x : Base) := res (fit p x) (north p) 0

theorem Horizon.forbid (hr : r∈Ioo 0 R) (hs : Stem p m R) (hu : Free p m R) (hd : 0<D p m R) :
    ∀ᶠ w in 𝓝 (base p,m), p.A<w.1.1 → (fit p w.1).field.eval w.2=0 → capH p w.1≤0 → 0<height p w.1 →
      ∀x∈Ico r R, 0<D (fit p w.1) w.2 x := by
  have hh := (hs.part hr.1).near h.zero
  have hc := hh.1 R ⟨hr.2.le,le_rfl⟩
  have hl : Continuous (fun w : Base × Plane => res (fit p w.1) (angle p 0) 0) := by
    simp only [res,dip,off,g,fit,Params.k];fun_prop
  have hB : ContinuousAt (fun w : Base × Plane => (fit p w.1).β) (base p,m) := by
    have hp : 1+p.A≠0 := by linarith [h.pos]
    simp only [Params.β,Params.R,Params.xNull,fit]
    fun_prop (disch := simp [base,hp,h.toLargerSide.hp.2.2.2])
  filter_upwards [hh.2,h.still.cut (hr.1.trans hr.2) hu,hc.eventually_mem (Ioi_mem_nhds hd),
    hl.continuousAt.eventually_mem (Ioi_mem_nhds h.low),hB.eventually_mem (Ioi_mem_nhds h.beta),
    continuousAt_snd.snd.eventually_mem (Ioi_mem_nhds h.well.upper)] with w hw he hu hl hb hv hi hz ht hk x hx
  by_contra! hn
  have hp : Band (fit p w.1) := ⟨larger_fit h.toLargerSide (h.pos.trans hi),hl,ht⟩
  obtain ⟨c,hc⟩ := born hp hb.le hz hv hk hx.2 (fun y hy => hw y ⟨hx.1.trans hy.1,hy.2⟩) hn hu he
  exact hi.not_ge (h.greatest _ _ _ _ hc)

end Chambers.Ascend.Duets
