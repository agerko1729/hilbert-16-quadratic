import AscendValePeak261
import AscendValeTest261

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

open Shelf (grade)
variable {f : Coeff} {b : Bool} {i : ℝ} {a : Patch → Plane}

def returns (f : Coeff) (b : Bool) (a : Patch → Plane) : Set (ℝ × Patch) :=
  {w | w.2∈dock f b ∧ echo a w=0}

theorem Harbor.enters (u : Harbor f b p) (ha : Pin p (vertex p) a) :
    (u.c,code p)∈closure (returns f b a) := by
  have ht := u.fields.mono_left Peak.tail_le
  rw [u.here] at ht
  apply mem_closure_of_tendsto (u.paths.prodMk_nhds ht)
  filter_upwards [ha.match u.toFleet] with n hn
  refine ⟨u.docked n,?_⟩
  simp only [echo,form_code,hn]
  exact sub_eq_zero.mpr (u.nests n).mid.fix

def Fold (f : Coeff) (b : Bool) (p : Params) :=
  Gate f b p ∧ ∃ u : Harbor f b p, Cross p (vertex p) u.c ∧ deriv (δ p (vertex p)) u.c=0

theorem Fold.contact (h : Fold f b p) : Contact p := by
  obtain ⟨u,hc,ht⟩ := h.2
  exact ⟨u.c,hc,ht.le⟩

theorem at_fold (h : Mark p) (hg : 0<grade p) (hr : Cross p (vertex p) r)
    (hz : deriv (δ p (vertex p)) r=0) (ha : Pin p (vertex p) a) (hi : 0 ≤ i) :
    ∀ᶠ z in 𝓝 ((r,code p),(0:ℝ)),echo a z.1=0 →0<z.2 →
      Breach (form (forward (-wind p i) z.1.2 z.2)) (a (forward (-wind p i) z.1.2 z.2)) := by
  obtain ⟨L,R,w⟩ := cover_fold h hg hr hz
  let d := -wind p i
  have hw := w.stay h.toArea.toIndex ha h.zero
  rw [←start d (code p)] at hw
  have ht : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((r,code p),0) := by fun_prop
  filter_upwards [ht.eventually ((forward_reg d (code p,0)).continuousAt.eventually hw),
    continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds w.between.1 w.between.2),
    echo_fold h ha hr hg hz hi] with z hw hb h₁ h₂ h₃
  exact ⟨L,z.1.1,R,⟨hb,hw.span,hw.low,hw.high⟩,(h₁ h₃).trans_eq h₂⟩

theorem Fold.freed (h : Fold f b p) (hi : 0 ≤ i) (hv : Seat p b (-wind p i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),let q:=move p (-wind p i) t
      Gate f b q ∧ side q b ∧ Breach q (vertex q) ∧ 0<grade q := by
  have hg := h.contact.grows h.1.toMark
  obtain ⟨u,hr,hz⟩ := h.2
  obtain ⟨a,ha⟩ := pin h.1.toMark
  let d := -wind p i
  have hp := at_fold h.1.toMark hg hr hz ha hi
  have ht : Course f b p d := launch h.1.toMark ha (u.enters ha) (fun _ hz=>hz.1)
    (tangent h.1.toMark i).neg hv (hp.mono fun _ hh hz => hh hz.2)
  have h₀ : echo a (u.c,code p)=0 := by
    simp only [echo,form_code,ha.point];exact sub_eq_zero.mpr hr.fix
  have hk := (continuousAt_const (y:=(u.c,code p))).prodMk (continuousAt_id (x:=(0:ℝ)))
  have hw : Tendsto (fun t=>forward d (code p) t) (𝓝[>] (0:ℝ)) (𝓝 (code p)) := by
    have hh := (forward_reg d (code p,0)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [Function.comp_def,id_eq,start] using hh.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht,(hk.eventually hp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    hw.eventually (ha.vertex h.1.toMark),hw.eventually ((grade_cont h.1.toMark.toArea.toIndex).eventually_mem
      (Ioi_mem_nhds hg))] with t ht hp hh hj hg
  have he : Breach (form (forward d (code p) t)) (a (forward d (code p) t)) := hp h₀ hh
  rw [hj ht.1.toMark] at he
  exact ⟨ht.1,ht.2,he,hg⟩

end Chambers.Ascend.Basin.Vale
