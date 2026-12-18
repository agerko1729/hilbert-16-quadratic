import RichFlat261
import SingleStreet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m u : ℝ}
theorem streetArm (ha:1<A) (hu:A<u) (ht:m^2<u) (hm:m<0) : Arm A m 0 u := by
  refine ⟨ha,hu,ht,by linarith,?_⟩
  simp [sign,L]
  exact mul_neg_of_neg_of_pos (by linarith only [hm]) (by linarith only [hu])
theorem Arm.along (w:Arm A m 0 u) (hv:0<v) (hk:0<k) : pair v k A m 0 u∈Pair.mixed := by
  have sh:=(w.full hv hk)
  obtain ⟨ha,hb,hm⟩:=w.half hv hk
  have hy:(model v k A m 0 u).Light:=⟨sh,ha,hb,hm,sh.flat hb (by simp [P])⟩
  have hs:=hy.inside
  rw [Pair.ride,wall_eq] at hs
  exact hs
theorem Arm.unite (h:Arm A m 0 u) (hv:0<v) (hk:0<k) : JoinedIn Pair.mixed (pair v k A m 0 u) stop := by
  have join {w l B n y:ℝ}(j:Arm B n 0 y)(hw:0<w)(hl:0<l):
      JoinedIn Pair.mixed (pair v k A m 0 u) (pair w l B n 0 y) := by
    have hx:=path (Binest.Simul.mix v w) (Binest.Simul.mix k l) (Binest.Simul.mix A B) (Binest.Simul.mix m n) (fun _=>0) (Binest.Simul.mix u y)
      (fun _ _=>⟨(Binest.Simul.blending ..).continuousAt,(Binest.Simul.blending ..).continuousAt,
        (Binest.Simul.blending ..).continuousAt,(Binest.Simul.blending ..).continuousAt,continuousAt_const,
        (Binest.Simul.blending ..).continuousAt⟩) (by
        intro t ht
        have ha:1<Binest.Simul.mix A B t:=Binest.Simul.above h.width j.width ht
        have hu:Binest.Simul.mix A B t<Binest.Simul.mix u y t:=by
          have hh:=Binest.Simul.above (sub_pos.mpr h.scale) (sub_pos.mpr j.scale) ht
          unfold Binest.Simul.mix at *;linarith only [hh]
        have hs:(Binest.Simul.mix m n t)^2<Binest.Simul.mix u y t:=by
          have hh:=Binest.Simul.above (sub_pos.mpr h.roots) (sub_pos.mpr j.roots) ht
          have hi:=mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (m-n))
          unfold Binest.Simul.mix at *;nlinarith only [hh,hi]
        have hm:Binest.Simul.mix m n t<0:=by
          have hh:=Binest.Simul.above (show 0< -m by linarith only [h.other])
            (show 0< -n by linarith only [j.other]) ht
          unfold Binest.Simul.mix at *;linarith only [hh]
        exact ⟨(zero_lt_one.trans ha).ne',(streetArm ha hu hs hm).along
          (Binest.Simul.above hv hw ht) (Binest.Simul.above hk hl ht)⟩)
    simpa only [Binest.Simul.start,Binest.Simul.finish] using hx
  exact (join (stroll (r:=0) (by norm_num)).1 zero_lt_one zero_lt_one).trans
    (across (r:=0) (s:= -1/4) (by norm_num) (by norm_num))
theorem flat_join {a:Pair} (h:a.Skeleton) (he:a.μ=0) (hp:0<a.β) (ha:angularTag (a.form 0)=1) :
    JoinedIn Pair.mixed (a.ride 1 (-a.β)) stop := by
  obtain ⟨v,k,A,b,d,V,hv,hk,hA,eq⟩:=scale_parameters h.good
  have hn: A≠0:=(zero_lt_one.trans hA).ne'
  have hb:b=0:=by
    rw [eq] at he
    change k*b/A=0 at he
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hn)).resolve_left hk.ne'
  have hV:0<V:=by
    have hx:=h.cross
    rw [Pair.cross,he] at hx
    simp only [zero_pow two_ne_zero,mul_zero,zero_add] at hx
    rw [eq] at hx
    exact pos_of_mul_pos_right hx (mul_nonneg hv.le (sq_nonneg k))
  have hd:d/2<0:=by
    rw [eq] at hp
    change 0< -v*k*d at hp
    linarith only [neg_of_mul_pos_right hp (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) hk).le]
  have hu:a=model v k A (d/2) 0 (V+A):=by
    rw [eq,hb];unfold model;congr 1 <;>ring
  have hl:Chambers.delta (a.form 0)<0:=by
    rcases lt_or_gt_of_ne h.delta with hl|hl
    · exact hl
    have hh:angularTag (a.form 0)=3:=ite_eq_left hl
    omega
  rw [←a.delta_eq 0 (-a.β),hu,wall_eq,discriminant hn] at hl
  have hm: (d/2)^2<V+A:=sub_neg.mp (neg_of_mul_neg_right
    (neg_of_mul_neg_left hl (sq_nonneg _)) (by positivity))
  rw [Pair.ride,hu,wall_eq]
  exact (streetArm hA (by linarith) hm hd).unite hv hk
end Chambers.Twin.Branch.Mixed