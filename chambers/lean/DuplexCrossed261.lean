import DuplexFlee261

/-! A last obstruction cannot bound a chamber with fewer
than four cycles. The local alternatives come from genuine
periodic images at the same coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open Crest
variable {p : Params} {w : Plane}

theorem Last.crossed (h : Last p w) (hc : (field (model p)).cycles.encard<4) : False := by
  obtain ⟨g⟩ := scene h
  obtain ⟨A,hA,B,hB,hv⟩ := mem_nhds_prod_iff.mp g.near
  obtain ⟨l,r,ht,ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨b,d,hs,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have H (u : Plane) (hu : u.1∈Ioo l r) (hu' : u.2∈Ioo b d) :=
    hv (show u∈A ×ˢ B from ⟨ha hu,hb hu'⟩)
  have hout (s : ℝ) (hh : s∈Ioo b d) (hn : s≠w.2) (h₀ : 0≤s) :
      ∀ᶠ u : Plane in 𝓝 w, ¬JoinedIn U (model p) (F p (u.1,s)) := by
    have hp := H (w.1,s) ht hh
    have hm : F p (w.1,s)∈U := by
      by_contra he
      obtain ⟨y,hy,hr,hg⟩ := (hp.2.2.2.1 ⟨h.blocked.1.1,h₀⟩).mp he
      rw [hp.1.unique g.within g.stationary hy hg,g.at_x] at hr
      exact hn hr.symm
    exact continuousAt_fst.eventually (bypass h h₀ hp.2.1 hm)
  obtain ⟨u,hu,hu'⟩ := exists_between hs.2
  have hh : u∈Ioo b d := ⟨hs.1.trans hu,hu'⟩
  have h₀ := h.blocked.1.2
  have hv' : ∀ᶠ z : Plane in 𝓝 w, 0<w.2 → ∃ v∈Ioo b d, 0≤v ∧ v<z.2 ∧
      ¬JoinedIn U (model p) (F p (z.1,v)) := by
    by_cases hc' : 0<w.2
    swap
    · exact Eventually.of_forall (fun _ h₁ => (hc' h₁).elim)
    obtain ⟨v,hv₁,hv₂⟩ := exists_between (max_lt hs.1 hc')
    have hi : v∈Ioo b d := ⟨(le_max_left _ _).trans_lt hv₁,hv₂.trans hs.2⟩
    have hi' : 0≤v := (le_max_right _ _).trans hv₁.le
    filter_upwards [hout v hi hv₂.ne hi',continuousAt_snd.eventually_mem (Ioi_mem_nhds hv₂)] with z hz hk _
    exact ⟨v,hi,hi',hk,hz⟩
  have hx : ∀ᶠ z : Plane in 𝓝 w, z∉admitted p := by
    filter_upwards [continuousAt_fst.eventually_mem (Ioo_mem_nhds ht.1 ht.2),
      continuousAt_snd.eventually_mem (Ioo_mem_nhds hs.1 hu),
      hout u hh hu.ne' (h₀.trans hu.le),hv'] with z hz hz' hu₀ hv₀ he
    have hz₂ : z.2∈Ioo b d := ⟨hz'.1,hz'.2.trans hu'⟩
    obtain ⟨hg,_,hk,hm,hn⟩ := H z hz hz₂
    have ho (v : ℝ) (hv : v∈Ioo b d) (hv₁ : 0≤v)
        (hc' : ∀x∈Icc g.L g.R,Crest.radial g.J (x,z.1)=0 → g.J (x,z.1)∉uIcc z.2 v) :
        JoinedIn U (model p) (F p (z.1,v)) := by
      apply he.2.2.trans
      apply line (g:=fun a => F p (z.1,a)) ((field_cont p).comp (continuous_const.prodMk continuous_id))
        (a:=z.2)
      intro a ha'
      have ha₁ : a∈Ioo b d := ordConnected_Ioo.uIcc_subset hz₂ hv ha'
      have ha₂ : 0≤a := (le_min he.1.2 hv₁).trans ha'.1
      by_contra hi
      obtain ⟨y,hy,hj,hd⟩ := ((H (z.1,a) hz ha₁).2.2.2.1 ⟨he.1.1,ha₂⟩).mp hi
      exact hc' _ hy hd (hj.symm ▸ ha')
    have hne : ∀x∈Icc g.L g.R,Crest.radial g.J (x,z.1)=0 → g.J (x,z.1)≠z.2 :=
      fun x h₁ h₂ h₃ => (hm he.1).mpr ⟨x,h₁,h₃,h₂⟩ he.2.2.target_mem
    have hf := (few he.2.2 hc).not_ge
    rcases hg.draw.region hg.trend hk hne (fun ht' => hf (hn ht')) with hlow|⟨⟨x,hx₁,hx₂,hx₃⟩,hhigh⟩
    · apply hu₀
      apply ho u hh (h₀.trans hu.le)
      rw [uIcc_of_le hz'.2.le]
      exact fun y hy h₁ h₂ => (hlow _ hy h₁).not_ge h₂.1
    have hy := g.before (h.maximal _ he)
      (fun v hv => (H (v,w.2) ⟨hz.1.trans_le hv.1,hv.2.trans_lt ht.2⟩ hs).1) hx₁ hx₂
    obtain ⟨v,hi,hi',hj,hj'⟩ := hv₀ ((he.1.2.trans_lt hx₃).trans_le hy)
    apply hj'
    apply ho v hi hi'
    rw [uIcc_of_ge hj.le]
    exact fun y hy h₁ h₂ => (hhigh _ hy h₁).not_ge h₂.2
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp h.blocked.2.2.2 _ hx
  exact hu hu'

theorem Hub.first (h : Hub p) (hs : 0<diff p) (hu : model p∈U)
    (hc : (field (model p)).cycles.encard<4) : Reached p := by
  by_contra he
  obtain ⟨w,hw⟩ := maximize ⟨h,hs,hu,he⟩
  exact hw.crossed hc
end Chambers.Fence.Two