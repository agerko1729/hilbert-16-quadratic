import HingePierLip261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}

theorem down_bell (he:vel f m=0) (hp:Down f m):Bell f:=by
  obtain ⟨x,hx,_⟩:=hp.hit he
  obtain ⟨G,_,hG⟩:=hx.1.orbit ((field_eval ..).trans he) (sub_eq_zero.mp hx.2)
  exact ⟨G,hG.periodic⟩
theorem Go.run (hh:Go b) (hq:b.q<0):∀ᶠt in 𝓝[>] (0:ℝ),Go (shift b t):=by
  have h:=hh.1
  obtain ⟨z,hz⟩:=hh.2
  have hm:𝓝[>] (0:ℝ)≤𝓝 (0:ℝ):=nhdsWithin_le_nhds
  filter_upwards [hh.opens,(valid h hq).filter_mono hm,
    ((moves h).eventually hz.1.yard.near).filter_mono hm,((Pier.near h).eventually (hh.near hq)).filter_mono hm] with t hd ht hy hu
  rw [same] at hu
  have ha:=marked ht.1 ht.2.1 (save (hy ht.2.2) hd)
  exact hu ha (down_bell ht.2.2 hd)
theorem impossible (hp:Go b) (hq:b.q<0):False:=by
  obtain ⟨b,h,hq,hr⟩:=hp.bottom hq
  obtain ⟨t,ht,hp⟩:=((h.run hq).and (show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin)).exists
  exact (lower h.1 hp).not_ge (hr (Ascend.base (shift b t)) ht)
theorem opposite (hf:Lost (model b) m z) (hb:LeastSide b) (hh:Credit (model b) m 2 1):False:=by
  have hm:0<m.2:=by simpa [jac,model] using hf.1.yard.2.2
  obtain ⟨rfl,hz⟩:=seated hb hm hf.1.room.zero hf.1.flat
  exact impossible ⟨marked hb hz hh,z,hf⟩ hb.right

end Pier

end Chambers.Hinge
