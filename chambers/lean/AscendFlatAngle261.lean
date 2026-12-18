import AscendWideStays261
import BautinMeasure261

/-! Vary the horizontal index at fixed angular gap,
keeping the marked zero. The perturbation preserves
the chamber and a full stack at a regular field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model opposite)
variable {p : Params} {m : Plane} {q : ℝ}

def angularGap (p : Params) := -(1-p.q)*(1+2*p.q)^2*p.C-p.q*(1+p.q)
def shellC (p : Params) (q : ℝ) := (-angularGap p-q*(1+q))/((1-q)*(1+2*q)^2)
def shellA (p : Params) (q : ℝ) := p.A*(1+2*q)/(1+2*p.q)
def swivel (p : Params) (m : Plane) (q : ℝ) : Params :=
  ⟨q,shellC p q,shellA p q,p.e,p.j+m.1*(shellA p q-p.A)-m.1^2*(q-p.q)-m.2^2*(shellC p q-p.C)⟩

theorem gap_form {q c : ℝ} (h : Bautin.Wide q c) : angularGap (opposite q c)=Bautin.gap q c := by
  change -(1-q)*(1+2*q)^2*(opposite q c).C-q*(1+q)=_
  linarith only [h.relation]

theorem gap_swivel (hq : 0<q) (hk : q<1) : angularGap (swivel p m q)=angularGap p := by
  have h₀ := sub_pos.mpr hk
  change -(1-q)*(1+2*q)^2*(shellC p q)-q*(1+q)=angularGap p
  unfold shellC
  field_simp
  ring

theorem swivel_orig (h : LargerSide p) : swivel p m p.q=p := by
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hc : shellC p p.q=p.C := by unfold shellC angularGap;field_simp;ring
  have ha : shellA p p.q=p.A := by unfold shellA;field_simp
  simp [swivel,hc,ha]

theorem swivel_eval (h : LargerSide p) (hq : 0<q) :
    vel (model (swivel p m q)) m=vel (model p) m := by
  have hp := h.left
  ext <;> simp [model,vel,hom,swivel]
  · ring
  unfold shellA
  field_simp

theorem swivel_cont (h : LargerSide p) : ContinuousAt (fun q => model (swivel p m q)) p.q := by
  have hq := h.left
  have hk := sub_pos.mpr h.right
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,swivel,shellA,shellC] <;> fun_prop (disch:=positivity)

theorem swivel_near (h : LargerSide p) (hb : 0<p.β) :
    ∀ᶠ q in 𝓝 p.q, LargerSide (swivel p m q) ∧ 0<(swivel p m q).β := by
  let g := swivel p m
  have hf : g p.q=p := swivel_orig h
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hA := h.pos
  have hh : 0<1+(g p.q).A := by rw [hf];positivity
  have hv : ContinuousAt (fun q => (g q).θ) p.q := by
    simp only [g,swivel,Params.θ,Params.k,shellC];fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun q => 1+4*(g q).k*(g q).C) p.q := by
    simp only [g,swivel,Params.k,shellC];fun_prop (disch:=positivity)
  have hl : ContinuousAt (fun q => (g q).β) p.q := by
    unfold Params.β
    refine ContinuousAt.div ?_ ?_ hh.ne'
    · simp only [g,swivel,Params.R,Params.xNull,shellC,shellA];fun_prop (disch:=positivity)
    simp only [g,swivel,shellA];fun_prop
  filter_upwards [Ioo_mem_nhds hq h.right,hv.eventually_mem (Iio_mem_nhds (by rw [hf];exact h.theta)),
    ht.eventually_mem (Ioi_mem_nhds (by rw [hf];exact h.contrast)),
    hl.eventually_mem (Ioi_mem_nhds (by rw [hf];exact hb))] with q hi hv ht hl
  have he := hi.1
  exact ⟨⟨by change 0<shellA p q;unfold shellA;positivity,he,hi.2,ht,hv⟩,hl⟩

theorem Stack.swivels (s : Stack p m) (h : LargerSide p) (hb : 0≤p.β) (hu : model p∈U) :
    ∀ᶠ q in 𝓝 p.q, LargerSide (swivel p m q) ∧ 0≤(swivel p m q).β ∧
      Nonempty (Stack (swivel p m q) m) ∧ JoinedIn U (model p) (model (swivel p m q)) := by
  obtain ⟨B,hB⟩ := s.full_box h hb
  have hc := (swivel_cont (m:=m) h).tendsto
  rw [swivel_orig h] at hc
  have hv : Continuous (fun f => tr f m) := by unfold tr;fun_prop
  have ht : 0<tr (model p) m := (trace p m).symm.trans_gt (s.larger_source h).1
  have hz := (Capture.upper (model p) hu).mark hu ((evalu p m).symm.trans s.low.zero)
  filter_upwards [swivel_near (m:=m) h hB.beta,hc.eventually (Duet.Hyper.near_join hu),
    ((hv.tendsto _).comp hc).eventually (Ioi_mem_nhds ht),
    (hc.prodMk_nhds tendsto_const_nhds).eventually hz] with q hw hj ht hz
  have he := (swivel_eval (m:=m) h hw.1.left).trans ((evalu p m).symm.trans s.low.zero)
  have hn := congrArg Prod.snd (hz he)
  change ((field (model (swivel p m q))).nest m).encard=((field (model p)).nest m).encard at hn
  simp only [model_field] at hn
  exact ⟨hw.1,hw.2.le, stack s.low.pos ((evalu _ _).trans he)
    ((trace _ _).trans_gt ht).ne' (s.count.trans_eq hn.symm),hj⟩

end Chambers.Ascend