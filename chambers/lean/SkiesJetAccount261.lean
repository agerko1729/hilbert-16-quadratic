import SkiesJetGauge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p d D C:ℝ} {x:Patch} {e:Bool}
structure Account (e:Bool) (p d D:ℝ) (x:Patch):Prop extends Terrain p x where
  mass:2*d≤gauge e p d (box p) x
  top: -D≤gauge e p d (-box p) x
  low:2*d≤gauge e p d (depth p) x
  lock:2*d≤gauge e p d (key e p) x
theorem Account.data (h:Account e p d D x) (hd:0<d):Range p d (D+d) x ∧ d≤key e p x:=by
  have hh:=mul_lt_mul_of_pos_left (h.toTerrain.toBase.score_small (e:=e)).2 hd
  have hi {F:Patch→ℝ} (hv:2*d≤gauge e p d F x):d≤F x:=by unfold gauge at hv;linarith only [hv,hh]
  have hu:=hi h.lock
  have hl:=h.top
  unfold gauge at hl
  simp only [Pi.neg_apply] at hl
  refine ⟨⟨h.toTerrain,hi h.mass,by linarith only [hl,hh],hi h.low,?_⟩,hu⟩
  cases e
  · exact .inl hu
  exact .inr hu
theorem Terrain.start (hx:Terrain p x):∃d D,0<d ∧ Account e p d D x:=by
  let d:=min (box p x) (min (depth p x) (key e p x))/3
  have hd:0<d:=div_pos (lt_min hx.toBase.box_pos (lt_min hx.toBase.depth_pos hx.key_pos)) (by norm_num)
  have hh:=mul_lt_mul_of_pos_left (hx.toBase.score_small (e:=e)).1 hd
  have he:3*d=min (box p x) (min (depth p x) (key e p x)):=by unfold d;ring
  have hi {F:Patch→ℝ} (hv:min (box p x) (min (depth p x) (key e p x))≤F x):2*d≤gauge e p d F x:=by
    unfold gauge;linarith only [hv,he,hh]
  exact ⟨d,-gauge e p d (-box p) x,hd,hx,hi (min_le_left ..),by simp,
    hi ((min_le_right ..).trans (min_le_left ..)),hi ((min_le_right ..).trans (min_le_right ..))⟩

def active : Bool→Trine.Data→Prop | true=>Signal | false=>Dry
def region (e:Bool) (p C:ℝ):Set Patch:={x|Terrain p x ∧ Patch.active e (model p x C)}
theorem Terrain.advance (h:Terrain p x) (hc:0<C):
    ∀ᶠ z:Patch×ℝ in 𝓝 (x,0),0<z.2 → Patch.active e (model p z.1 C) → Patch.active e (model p (line z.1 (dir e h) z.2) C):=by
  cases e
  · simpa only [Patch.active,dir,sign,one_smul] using h.forward hc
  filter_upwards [h.reverse hc] with z hz ht hv
  exact hz ht (Signal.not_dry hv)
theorem Terrain.steps (hx:Terrain p x) (hc:0<C) (hd:0<d):
    ∀ᶠ z:Patch×ℝ in 𝓝 (x,0),0<z.2 →
      score e p z.1<score e p (line z.1 (dir e hx) z.2) ∧
      (Account e p d D z.1 → Account e p d D (line z.1 (dir e hx) z.2)) ∧
      (z.1∈region e p C → line z.1 (dir e hx) z.2∈region e p C):=by
  let v:=dir e hx
  have hc':Continuous (fun z:Patch×ℝ=>line z.1 v z.2):=by unfold line;fun_prop
  have he:Tendsto (fun z:Patch×ℝ=>line z.1 v z.2) (𝓝 (x,0)) (𝓝 x):=by simpa using hc'.tendsto (x,0)
  obtain ⟨hs,ht,hu,hv⟩:=hx.rises (e:=e)
  have hb:=hx.toBase.formulas.2.2.1
  have hi:0≤fderiv ℝ (-box p) x v:=by rw [fderiv_neg,neg_apply,hu,neg_zero]
  filter_upwards [local_increase ((hx.toBase.score_smooth (e:=e)).hasStrictFDerivAt one_ne_zero) hs,
    he.eventually hx.near,gauge_up hx hd hb hu.ge,gauge_up hx hd hb.neg hi,
    gauge_up hx hd hx.toBase.formulas.2.2.2.1 hv.ge,gauge_up hx hd hx.toBase.key_smooth ht.le,hx.advance (e:=e) hc]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁ h₈,fun h=>⟨h₂,h.mass.trans (h₃ h₈).le,h.top.trans (h₄ h₈).le,h.low.trans (h₅ h₈).le,
    h.lock.trans (h₆ h₈).le⟩,fun h=>⟨h₂,h₇ h₈ h.2⟩⟩
end Chambers.Skies.Median.Jet.Patch