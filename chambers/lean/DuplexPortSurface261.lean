import DuplexCloud261

/-! Paths on the usable part of the Hopf sheet lift uniformly
to the two-cycle side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (model Bay)
open Ascend (sheet score)
variable {p q : Params}

def surface := {f | ∃p,Wall p ∧ Ready p ∧ model p=f}
def arrive (f : Coeff) (p : Params) := ∀ᶠ t in 𝓝[<] (0:ℝ),JoinedIn U f (model (detune p t))
def tilt (v : ℝ × Coeff) : Coeff := v.2+v.1 • ![1,0,0,0,0,0,0,0,0,0,0,0]
theorem tilt_reg : Continuous tilt := by unfold tilt;fun_prop
theorem tilt_model (p : Params) (t : ℝ) : tilt (t,model p)=model (detune p t) := by
  ext i;fin_cases i <;> simp [tilt,model,Two.asRaw,Offset.Raw.make,detune,offset,Ascend.fit,Ascend.base]
theorem wall_local {f : Coeff} (hf : f∈surface) :
    ∀ᶠ z in 𝓝 ((0:ℝ),f),z.2∈surface → z.1<0 → tilt z∈U := by
  obtain ⟨p,hp,hr,rfl⟩ := hf
  have ht := tilt_reg.tendsto (0,model p)
  rw [tilt_model,detune_zero] at ht
  filter_upwards [ht.eventually hr] with z hz hq hs
  obtain ⟨q,hq,_,he⟩ := hq
  have hv : model (detune q z.1)=tilt z := by rw [←tilt_model,he]
  rw [←hv]
  exact (hz _ (detune_bay hq.bay _) hv (by rw [hq.height];exact hs)).valid
theorem arrive.cross {f : Coeff} (h : arrive f p) (hg : JoinedIn surface (model p) (model q)) : arrive f q := by
  obtain ⟨γ,hγ⟩ := hg
  have he : ∀ᶠ t in 𝓝 (0:ℝ),∀v∈range γ,v∈surface → t<0 → tilt (t,v)∈U := by
    apply (isCompact_range γ.continuous).eventually_forall_of_forall_eventually
    rintro _ ⟨t,rfl⟩
    exact wall_local (hγ t)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,h] with t ht hn hh
  have hc : Continuous (fun v : Coeff => tilt (t,v)) := tilt_reg.comp (continuous_const.prodMk continuous_id)
  have hj : JoinedIn U (tilt (t,model p)) (tilt (t,model q)) :=
    ⟨γ.map hc,fun r => ht _ (mem_range_self r) (hγ r) hn⟩
  rw [tilt_model,tilt_model] at hj
  exact hh.trans hj
theorem Alive.arrives (h : Alive p) : arrive (model p) (endAt p) := by
  have ht := h.route.choose_spec.front
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  let t := 1-s/p.R p.A
  have hg : t∈Ico 0 1 := by
    exact ⟨sub_nonneg.mpr ((div_le_one_of_neg ht).mpr hs.1.le),sub_lt_self _ (div_pos_of_neg_of_neg hs.2 ht)⟩
  have hh : detune (endAt p) s=go p t := by
    rw [endAt,Port.goes,Port.goes]
    change Two.rise p (p.j-1*p.R p.A+s)=Two.rise p (p.j-t*p.R p.A)
    congr 1
    unfold t;field_simp [ht.ne];ring
  rw [hh];exact h.lift hg

theorem line {a b : ℝ} {v : ℝ → Params} (h : a≤b)
    (hc : ContinuousOn (fun x => model (v x)) (Icc a b))
    (hh : ∀x∈Icc a b,Wall (v x) ∧ Ready (v x)) :
    JoinedIn surface (model (v a)) (model (v b)) := by
  let z (s : ℝ) := a+(b-a)*s
  have hz : MapsTo z (Icc 0 1) (Icc a b) := by
    intro s hs
    unfold z
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hs.1),
      by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) hs.2]⟩
  apply JoinedIn.ofLine (hc.comp (by unfold z;fun_prop) hz) (by simp [z]) (by simp [z])
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,(hh _ (hz hx)).1,(hh _ (hz hx)).2,rfl⟩

theorem sheet_bay (h : Bay p) {z : Plane} (ha : 0<z.1) : Bay (sheet p z) := ⟨h.q,h.k,ha,h.gap⟩
theorem sheet_root (h : Bay p) {z : Plane} (ha : 0<z.1) : (sheet p z).R (sheet p z).A=0 := by
  rw [Ascend.height_eq (sheet_bay h ha).range];exact sub_self _
theorem pulse_open (h : Wall p) (hv : Pulse p) :
    ∀ᶠ z in 𝓝 (p.A,p.e), Wall (sheet p z) ∧ Pulse (sheet p z) := by
  have hc : Continuous (fun z => model (sheet p z)) := (Ascend.fit_cont p).comp (Ascend.lift_continuous p)
  have hv' : Continuous (fun z => Ascend.vertex (sheet p z)) := by
    change Continuous (fun z : Plane => (-p.t,z.1));fun_prop
  have ht := (hc.prodMk hv').tendsto (p.A,p.e)
  rw [h.focus.sheet_eq] at ht
  obtain ⟨b,_,_,hh⟩ := h.outline.near
  filter_upwards [ht.fst_nhds.eventually hh,ht.eventually (Peak.near hv h.zero),
    continuousAt_fst.eventually_mem (Ioi_mem_nhds h.bay.A)] with z ha hb hp
  exact ⟨(ha _ (sheet_bay h.bay hp) rfl).wall (sheet_root h.bay hp),hb⟩
end Chambers.Fence.Port