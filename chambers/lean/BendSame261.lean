import BendUniform261
import BendReach261
import BendDecode261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
variable {f : Coeff}
theorem Well.Prime.equal_route {w v : Well} (h : w.Prime) (k : v.Prime) (he : w=v) :
    h.route=k.route := by subst v;rfl

namespace Slopes
variable {w v : Slopes} {g x y : ℝ}
theorem Sector.same (h : w.Sector g) (k : v.Sector g) (hx : w.Clear g x) (hy : v.Clear g y)
    (hf : (h.prime hx).route.Chooses f) : (k.prime hy).route.Chooses f := by
  obtain ⟨r,hr⟩ := h.uniform k
  let a : unitTime := ⟨0,by norm_num⟩
  let b : unitTime := ⟨1,by norm_num⟩
  have ha : w.slide v a=w := by simp [Slopes.slide,a,blend]
  have hb : w.slide v b=v := by simp [Slopes.slide,b,blend]
  have hp : w.Clear g r := ha ▸ hr a
  have hq : v.Clear g r := hb ▸ hr b
  have hv (t:unitTime) := (h.slide k t).prime (hr t)
  have h₁ := (hv a).equal_route (h.prime hp) (by rw [ha])
  have h₂ := (hv b).equal_route (k.prime hq) (by rw [hb])
  let : PreconnectedSpace unitTime := Subtype.preconnectedSpace isPreconnected_Icc
  have hs : (hv a).route.Chooses f := h₁.symm ▸ h.extend hx hp hf
  have ht := (h.family k r).link hv (y:=b) isPreconnected_univ hs
  exact k.extend hq hy (h₂ ▸ ht)
end Slopes

namespace Well
variable {v w : Well} {t s : ℝ}
theorem Prime.same (h : v.Prime) (k : w.Prime) (hg : v.g=w.g) (hf : h.route.Chooses f) :
    k.route.Chooses f := by
  have hu : w.slopeData.Sector v.g := hg.symm ▸ k.sector
  have hv : w.slopeData.Clear v.g w.level := hg.symm ▸ k.clear
  have h₁ := (h.sector.prime h.clear).equal_route h h.rebuild
  have h₂ := (hu.prime hv).equal_route k (by rw [hg,k.rebuild])
  exact h₂ ▸ h.sector.same hu h.clear hv (h₁.symm ▸ hf)

theorem Full.same (h : v.Full t) (k : w.Full s) (hv : v.p≠1) (hw : w.p≠1) (hg : v.g=w.g) :
    JoinedIn U (-v.F t) (-w.F s) := by
  obtain ⟨u,hu,hvu,hx⟩ := h.reaches hv
  obtain ⟨z,hz,hwz,hy⟩ := k.reaches hw
  have hj := (hu.same hz (hvu.trans (hg.trans hwz.symm)) hx).unique hy
  simpa [orient,imageF,reflect_twice] using orient_joined (false,true) hj
end Well
end Chambers.Flank