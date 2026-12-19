import SurgeOuter261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
def Sees (q C:ℝ) (r:Slice) (m:Plane) (y:ℝ):=HasRay (field (F q C r)) m y ∧
    0<Confinement.delta (field (F q C r)) m y
def Wing (q C:ℝ) (r:Slice) (m:Plane) (y:ℝ):=∃ b∈hits (field (F q C r)) m,y<b
theorem Sees.stable (hs:Sees q C r m x) (he:vel (F q C r) m=0):
    ∀ᶠz in 𝓝 (r,m),Sees q C z.1 z.2 x:=by
  have h:=passes ((field_eval ..).trans he) hs.1
  have ha:ContinuousAt (fun z:Slice×Plane=>((F q C z.1,z.2),x)) (r,m):=
    (((continuous_iff_continuousAt.mpr (fun v=>(cont q C v).continuousAt)).comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt).prodMk continuousAt_const
  exact ha.tendsto.eventually (h.2.and (h.1.continuousAt.eventually_const_lt hs.2))
def Trip.Witness (w:Trip f q C r m):=∃ y,Sees q C r m y ∧ ∀ᶠi in (tail:Filter ℕ),Wing q C (w.v i) (w.n i) y
namespace Trip
variable (w:Trip f q C r m)
theorem ordinary (hx:Tendsto w.x tail (𝓝 x)) (hz:Red q C r m x G)
    (ht:0<deriv (Confinement.delta (field (F q C r)) m) x):w.Witness:=by
  have he: (field (F q C r)).eval m=0:=(field_eval ..).trans w.camp.zero
  have hu:0<pace ((F q C r,m),x):=(speed he hz.hit.1).symm ▸ ht
  have hp:∀ᶠz in 𝓝 ((F q C r,m),x),0<pace z:=(measured he hz.hit.1).eventually_const_lt hu
  obtain ⟨U,hU,V,hV,h⟩:=mem_nhds_prod_iff.mp hp
  obtain ⟨a,b,hb,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hc:ContinuousAt (fun y:ℝ=>((F q C r,m),y)) x:=by fun_prop
  have hk:=hc.eventually (passes he hz.hit.1).2
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos ht hz.hit.2
  obtain ⟨y,⟨hy,hh⟩,hy'⟩:=(((hk.and hh).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hb.2)).exists
  rw [sign_pos (sub_pos.mpr hy'.1)] at hh
  refine ⟨y,⟨hy,sign_eq_one_iff.mp hh⟩,?_⟩
  filter_upwards [(w.fields.prodMk_nhds w.marks).eventually hU,hx.eventually (Ioi_mem_nhds hb.1)] with i hs ht
  obtain ⟨z,hz,hx,hd⟩:=(w.haul i).outer (w.red i)
  refine ⟨z,hz,lt_of_not_ge fun hn=>?_⟩
  have h₁:0<pace ((F q C (w.v i),w.n i),z):=h (a:=((w.flow i,w.n i),z)) ⟨hs,hv ⟨ht.trans hx,hn.trans_lt hy'.2⟩⟩
  rw [speed (Loaded_good (w.haul i).loaded).1 hz.1] at h₁
  exact h₁.not_ge hd.le
end Trip
end Chambers.Rock.Surge