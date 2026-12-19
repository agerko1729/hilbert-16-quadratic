import JettySlope261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J) (hp:SinkMode p)
include w hp

theorem rise_strict (h:Cross p m x) (hx:x∈Ioo L I):0<deriv (δ p m) x:=by
  refine lt_of_le_of_ne (w.rise h hx) ?_
  intro hn
  have hn:=hn.symm
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action hp ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix

  have ht:∀ᶠ z in 𝓝 t,D z=D t → 0≤Motion.col D rad z:=by
    filter_upwards [continuousAt_snd.eventually (w.keeps ha hs he),hd.eventually_analyticAt,
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hx.1 hx.2)] with z hw hd hz he
    have hx' : Cross (fit p z.2) (a z.2) z.1 :=
      ⟨hw.zero,hw.pos,hw.ret _ ⟨hz.1.le,(hz.2.trans hw.ij).le⟩,sub_eq_zero.mp (he.trans h₀)⟩
    have hc:deriv (δ (fit p z.2) (a z.2)) z.1=Motion.col D rad z:=radial hd.differentiableAt
    rw [←hc]
    exact hw.rise hx' hz
  obtain ⟨z,⟨h₁,h₂⟩,he⟩:=(hf.and_eventually ht).exists
  exact h₂.not_ge (he h₁)

theorem fall_strict (h:Cross p m x) (hx:x∈Ioo I J):deriv (δ p m) x<0:=by
  refine lt_of_le_of_ne (w.fall h hx) ?_
  intro hn
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action hp ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix

  have ht:∀ᶠ z in 𝓝 t,D z=D t → Motion.col D rad z≤0:=by
    filter_upwards [continuousAt_snd.eventually (w.keeps ha hs he),hd.eventually_analyticAt,
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hx.1 hx.2)] with z hw hd hz he
    have hx' : Cross (fit p z.2) (a z.2) z.1 :=
      ⟨hw.zero,hw.pos,hw.ret _ ⟨(hw.li.trans hz.1).le,hz.2.le⟩,sub_eq_zero.mp (he.trans h₀)⟩
    have hc:deriv (δ (fit p z.2) (a z.2)) z.1=Motion.col D rad z:=radial hd.differentiableAt
    rw [←hc]
    exact hw.fall hx' hz
  obtain ⟨z,⟨h₁,h₂⟩,he⟩:=(hg.and_eventually ht).exists
  exact h₂.not_ge (he h₁)
end Curl
end Chambers.Ascend.Basin