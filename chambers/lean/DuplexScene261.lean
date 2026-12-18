import DuplexShape261
import DuplexQuartet261

/-! A window detecting exactly the forbidden coefficients
near a strong obstruction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two.Crest
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Ascend.Motion (col col_reg)
variable {p : Params} {w m : Plane} {r : ℝ}

structure Scene (p : Params) (w : Plane) where
  J : Plane → ℝ
  x : ℝ
  L : ℝ
  R : ℝ
  within : x∈Ioo L R
  at_x : J (x,w.1)=w.2
  stationary : radial J (x,w.1)=0
  near : ∀ᶠ u in 𝓝 w,
    Level J x w.1 L R u.1 ∧ Hub (slide p u) ∧
    (d2 J (x,w.1)=0 → J (L,u.1)<u.2 ∧ u.2<J (R,u.1)) ∧
    (u∈sheet p → (F p u∉U ↔ ∃ y∈Icc L R,J (y,u.1)=u.2 ∧ radial J (y,u.1)=0)) ∧
    (Trisect (cut J u.1) L R u.2 → 4≤(field (F p u)).cycles.encard)

theorem scene (h : Last p w) : Nonempty (Scene p w) := by
  have hH := h.blocked.2.1
  obtain ⟨G⟩ := h.blocked.2.2.1
  obtain ⟨x,hx⟩ := G.touch
  obtain ⟨a⟩ := branch hH G.zero G.high
  have hs := a.smooth hx.1
  have he : (fun v => a.D (v,w))=σ (slide p w) G.m := by simp [Branch.D,a.at_w]
  have hd : a.D (x,w)=0 := (congrFun he x).trans (sub_eq_zero.mpr hx.1.fix)
  have hv : radial a.D (x,w)=0 := by rw [radial,←(drv hs.1).deriv,he];exact hx.2
  have hr := a.signs h hx
  obtain ⟨g⟩ := graph (x:=x) (t:=w.1) (s:=w.2) hs.1 hd hr.2
  obtain ⟨h₁,h₂⟩ := g.special hv hr.1
  have h₃ := g.transfer h₁ (by rw [he];exact hH.cubic hx)
  have hreg := regular g.reg h₂ h₃
  have hp : ContinuousAt (fun u : Volume => (u.1,u.2.1)) (x,w) := by fun_prop
  have hb : ∀ᶠ z : Volume in 𝓝 (x,w), Reg g.J x w.1 (z.1,z.2.1) ∧
      (g.J (z.1,z.2.1)=z.2.2 → Cross (slide p z.2) (a.mark z.2) z.1) ∧
      (Touch (slide p z.2) (a.mark z.2) z.1 ↔ g.J (z.1,z.2.1)=z.2.2 ∧ radial g.J (z.1,z.2.1)=0) := by
    filter_upwards [hp.eventually hreg,hs.1.eventually_analyticAt,hs.2,g.all,g.critical,
      continuousAt_snd.eventually a.zeros] with z hR hD hZ hJ hK hm
    have hc : g.J (z.1,z.2.1)=z.2.2 → Cross (slide p z.2) (a.mark z.2) z.1 :=
      fun he' => ⟨hm.1,hm.2,hZ,sub_eq_zero.mp (hJ.mpr he')⟩
    have hd' : deriv (σ (slide p z.2) (a.mark z.2)) z.1=radial a.D z := (drv hD).deriv
    refine ⟨hR,hc,fun hn => ?_,fun hn => ⟨hc hn.1,hd'.trans ((hK (hJ.mpr hn.1)).mpr hn.2)⟩⟩
    have he' : a.D z=0 := sub_eq_zero.mpr hn.1.fix
    exact ⟨hJ.mp he',(hK he').mp (hd'.symm.trans hn.2)⟩
  obtain ⟨D,hD,B,hB,hw⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨l,r,hlr,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hD
  obtain ⟨L,hL,hL'⟩ := exists_between hlr.1
  obtain ⟨R,hR,hR'⟩ := exists_between hlr.2
  have H (u : Plane) (hu : u∈B) (y : ℝ) (hy : y∈Icc L R) :=
    hw (show (y,u)∈D ×ˢ B from ⟨hv ⟨hL.trans_le hy.1,hy.2.trans_lt hR'⟩,hu⟩)
  have H₀ : Level g.J x w.1 L R w.1 := fun y hy => (H w (mem_of_mem_nhds hB) y hy).1
  have hedge : ∀ᶠ u in 𝓝 w,d2 g.J (x,w.1)=0 → g.J (L,u.1)<u.2 ∧ u.2<g.J (R,u.1) := by
    by_cases he' : d2 g.J (x,w.1)=0
    swap
    · exact Eventually.of_forall (fun _ hn => (he' hn).elim)
    obtain ⟨ha,hb'⟩ := (H₀.draw.edge ⟨hL',hR⟩ h₁ H₀.trend).2 he'
    have hl := (hL'.trans hR).le
    have hc (y : ℝ) (hy : y∈Icc L R) : ContinuousAt (fun u : Plane => g.J (y,u.1)) w :=
      (H₀ y hy).1.continuousAt.comp (f:=fun u : Plane => (y,u.1)) (x:=w) (by fun_prop)
    filter_upwards [(hc L (left_mem_Icc.mpr hl)).eventually_lt continuousAt_snd (ha.trans_eq g.here),
      continuousAt_snd.eventually_lt (hc R (right_mem_Icc.mpr hl)) (g.here.symm.trans_lt hb')] with u hu hv _
    exact ⟨hu,hv⟩
  have hz : ∀ᶠ u : Volume in 𝓝 (x,w),u.1∈Icc L R := continuousAt_fst.eventually_mem (Icc_mem_nhds hL' hR)
  refine ⟨⟨g.J,x,L,R,⟨hL',hR⟩,g.here,h₁,?_⟩⟩
  filter_upwards [hB,persists hH,hedge,a.capture h hx hz] with u hu hi he' ha
  refine ⟨fun y hy => (H u hu y hy).1,hi,he',?_,?_⟩
  · intro hk
    constructor
    · intro ht
      obtain ⟨y,hy,hn⟩ := ha hk ht
      exact ⟨y,hn,(H u hu y hn).2.2.mp hy⟩
    rintro ⟨y,hy,he'',hg⟩
    exact ((H u hu y hy).2.2.mpr ⟨he'',hg⟩).invalid
  rintro ⟨d,e,f,hd',he'',hf,hf',hd₀,he₀,hf₀⟩
  have hx' := (H u hu d ⟨hd'.le,(he''.trans (hf.trans hf')).le⟩).2.1 hd₀
  let v : Ascend.Stack (slide p u) (a.mark u) := ⟨d,e,f,he'',hf,hx',
    (H u hu e ⟨(hd'.trans he'').le,(hf.trans hf').le⟩).2.1 he₀,
    (H u hu f ⟨((hd'.trans he'').trans hf).le,hf'.le⟩).2.1 hf₀,(hi.upper hx'.zero hx'.pos).2.ne'⟩
  exact hi.four v
end Chambers.Fence.Two.Crest