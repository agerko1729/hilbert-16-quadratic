import HingePierCredit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles Confinement One.Stable
open Ascend (hits)
variable {n:ℕ∞} {a b x y r:ℝ}

open Restoration
def Yard (f:Coeff) (m:Plane):=Corners.Room f m ∧ m∈(field f).good ∧ 0<(jac f m).1.2
theorem Post.yard (h:Post f m z):Yard f m:=by
  have hv:=h.ccw (1,0) (by simp)
  refine ⟨h.room,⟨(field_eval ..).trans h.room.zero,?_⟩,by simpa [spin,Affine.wedge,act] using hv⟩
  rw [field_trace,field_det,h.flat];linarith [h.room.det]
theorem Yard.near (h:Yard f m):∀ᶠu in 𝓝 (f,m),vel u.1 u.2=0→Yard u.1 u.2:=by
  have hd:Continuous (fun u:Coeff×Plane=>(jac u.1 u.2).1.2):=by unfold jac;fun_prop
  have he:=h.2.1.2
  rw [field_trace,field_det] at he
  filter_upwards [(continuous_fst.tendsto (f,m)).eventually (Zeros.leading_persists (leading_of_good_infinity h.1.inf)),
    (Zeros.tr_continuous.pow 2).continuousAt.eventually_lt (continuous_const.mul Zeros.det_continuous).continuousAt he,
    Zeros.det_continuous.continuousAt.eventually_const_lt h.1.det,hd.continuousAt.eventually_const_lt h.2.2] with u hl ht hp hh he
  exact ⟨⟨hl.2.trans h.1.low,he,hp⟩,⟨(field_eval ..).trans he,by rw [field_trace,field_det];exact ht⟩,hh⟩
theorem Yard.grow (h:Yard f m) (ht:tr f m<0) (hp:Fall f m a b):
    ∃x∈hits (field f) m,∃y∈hits (field f) m,x<y ∧ y<b:=by
  obtain ⟨y,hy,hh⟩:=hp.root h.1.zero
  have ha:0<a:=(hp.ray a ⟨le_rfl,hp.ab.le⟩).pos
  obtain ⟨G,he,hg⟩:=hh.1.orbit h.2.1.1 (sub_eq_zero.mp hh.2)
  have hr:=on_rim hg.periodic (h.1.surround hg.periodic) h.2.1 h.2.2
  have hi:=hr.all hh.1.pos ((pegs _).mpr (he.symm.subset (mem_singleton _)).1)
  obtain ⟨s,hj,hv⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    ((sink_sign ⟨h.2.1,(field_trace ..).trans_lt ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hk:Rays f m s a:=fun x hx=>hi _ ⟨hj.1.trans_le hx.1,hx.2.trans hy.1.le⟩
  obtain ⟨x,hx,he⟩:=hk.root h.1.zero hj.2 (mul_neg_of_neg_of_pos (hv (hk _ ⟨le_rfl,hj.2.le⟩)) hp.l)
  exact ⟨x,he,y,hh,hx.2.trans hy.1,hy.2⟩
theorem save (h:Yard f m) (hd:Down f m):Credit f m 2 1:=by
  obtain ⟨a,b,hx⟩:=hd
  filter_upwards [h.near,hx.near h.1.zero] with q hh hw he ht
  rw [mul_one] at ht
  obtain ⟨x,hx,y,hy,hxy,_⟩:=(hh he).grow ht hw
  exact ((encard_pair hxy.ne).symm.trans_le (encard_mono (pair_subset hx hy))).trans (bound (hh he).1 ht.ne)
theorem store (h:Yard f m) (hd:Pair f m):Credit f m 3 1:=by
  obtain ⟨a,b,r,hx⟩:=hd
  filter_upwards [h.near,hx.near h.1.zero] with q hh hw he ht
  rw [mul_one] at ht
  obtain ⟨x,hx,y,hy,hxy,hb⟩:=(hh he).grow ht hw.fall
  obtain ⟨z,hz,hu⟩:=hw.next he
  have hr:({x,y,z}:Set ℝ).encard=3:=by
    rw [encard_insert_of_notMem (by simp [hxy.ne,(hxy.trans (hb.trans hz.1)).ne]),encard_pair (hb.trans hz.1).ne]
    norm_num
  exact (hr.symm.trans_le (encard_mono (insert_subset hx (pair_subset hy hu)))).trans (bound (hh he).1 ht.ne)

end Pier

end Chambers.Hinge
