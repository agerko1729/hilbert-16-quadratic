import AscendValeMeter261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open ChamberWeakBound (label X)
open Shelf (grade)
variable {L : ℝ} {A : Set Plane} {f : Coeff} {b : Bool}

def radar (L : ℝ) (w : Plane × Plane) : Patch :=
  let p := sheet₀ w.1
  let a := cap p L*w.2.1
  let e := (p.C+(1+p.q)*p.t^2)*(1-a)-weight p L*a*w.2.2
  (w.1,a,e,ceiling p a e)

theorem radar_cont {w : Plane × Plane} (h : Index (sheet₀ w.1))
    (hl : 0<L) (ha : admissible (sheet₀ w.1) L) : ContinuousAt (radar L) w := by
  have hd : ContinuousAt (fun z : Plane × Plane => cap (sheet₀ z.1) L) w :=
    (cap_cont h hl ha).comp continuousAt_fst
  have he : ContinuousAt (fun z : Plane × Plane => weight (sheet₀ z.1) L) w :=
    (weight_cont L).continuousAt.comp continuousAt_fst
  have hq : ContinuousAt (fun z : Plane × Plane => (sheet₀ z.1).q) w := continuousAt_fst.fst
  have hc : ContinuousAt (fun z : Plane × Plane => (sheet₀ z.1).C) w := continuousAt_fst.snd
  have ht : ContinuousAt (fun z : Plane × Plane => (sheet₀ z.1).t) w := by
    have hh : 1+2*w.1.1≠0 := h.bank.ne'
    simp only [sheet₀,form,Params.t];fun_prop
  change ContinuousAt (fun z => radar L z) w
  simp only [radar,ceiling]
  fun_prop

def plate (A : Set Plane) (L : ℝ) := radar L '' (A ×ˢ (Icc 0 1 ×ˢ Icc 0 1))
theorem covered (h : Mark p) (ht : Contact p) (hl : label p≤L) (hv : admissible p L)
    (ha : angle p∈A) : code p∈plate A L := by
  obtain ⟨hu,hj⟩ := limits h ht hl hv
  have ha' := h.toArea.pos
  have hb := h.theta.trans h.toArea.back
  have hx := ha'.trans hu
  have hy := hb.trans_le hj
  refine ⟨(angle p,p.A/cap p L,p.β/(weight p L*p.A)),
    ⟨ha,⟨(div_pos ha' hx).le,(div_le_one hx).mpr hu.le⟩,
      ⟨(div_pos hb hy).le,(div_le_one hy).mpr hj⟩⟩,?_⟩
  have hw : cap (sheet₀ (angle p)) L=cap p L := rfl
  have hs : cap p L*(p.A/cap p L)=p.A := by field_simp
  have hv' : weight (sheet₀ (angle p)) L*p.A*(p.β/(weight p L*p.A))=p.β :=
    mul_div_cancel₀ _ hy.ne'
  have he : ((sheet₀ (angle p)).C+(1+(sheet₀ (angle p)).q)*(sheet₀ (angle p)).t^2)*(1-p.A)-p.β=p.e := by
    change (p.C+(1+p.q)*p.t^2)*(1-p.A)-p.β=p.e
    rw [←exchange h];unfold Shelf.red;ring
  simp only [radar,hw,hs,hv',he,show ceiling (sheet₀ (angle p)) p.A p.e=p.j from h.ceiling];rfl

structure Board (A : Set Plane) (L : ℝ) : Prop where
  compact : IsCompact A
  pos : 0<L
  bounds : ∀ v∈A,Index (sheet₀ v) ∧ admissible (sheet₀ v) L

theorem Board.one (h : Mark p) : Board {angle p} (label p) := by
  refine ⟨isCompact_singleton,label_pos h,?_⟩
  rintro _ rfl
  exact ⟨⟨h.low,h.high,h.ne,h.force,h.theta⟩,strict_brink h⟩

theorem Board.compact_plate (g : Board A L) : IsCompact (plate A L) := by
  apply (g.compact.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
  intro w hw
  obtain ⟨hi,hv⟩ := g.bounds w.1 hw.1
  exact (radar_cont hi g.pos hv).continuousWithinAt

theorem grade_cont (h : Index p) : ContinuousAt (fun z => grade (form z)) (code p) := by
  have h₁ : 1+2*(code p).1.1≠0 := h.bank.ne'
  have h₂ : 1-(code p).1.1≠0 := h.k_pos.ne'
  simp only [grade,Shelf.power,Shelf.red,Params.t,Params.k,Params.θ,form]
  fun_prop (disch := positivity)

theorem tag_cont (h : Area p) : ContinuousAt (fun z => tag (form z)) (code p) := by
  have h₁ : 1+2*(code p).1.1≠0 := h.bank.ne'
  have h₂ : (1-(code p).1.1)*(code p).2.1-1-(code p).1.1≠0 := (X_pos h).ne'
  simp only [tag,Shelf.red,Params.t,Params.k,X,form]
  fun_prop (disch := positivity)

end Chambers.Ascend.Basin.Vale
