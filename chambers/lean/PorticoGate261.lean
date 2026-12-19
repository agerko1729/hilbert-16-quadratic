import PorticoFace261
import QuayEnd261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {m:Plane} {M:Matrix2} {s:ℝ} {u:Data}
def Near (f g:Coeff) (m:Plane):=∃ᶠ q in 𝓝 (g,m),vel q.1 q.2=0 ∧ tr q.1 q.2<0 ∧ JoinedIn U (-f) q.1
def Border (f g:Coeff):=∃ᶠ k in 𝓝 g,vel k 0=0 ∧ tr k 0<0 ∧ JoinedIn U (-f) k
lemma Border.near (h:Border f g):Near f g 0:=by
  have hc:Continuous (fun k:Coeff=>(k,(0:Plane))):=by fun_prop
  exact (hc.tendsto g).frequently h
lemma Frame.border (h:Frame u g m) (hk:Near f g m):Border f (Data.model u):=by
  obtain ⟨M,s,hd,hs,he⟩:=h
  let K:=fun q:Coeff×Plane=>change (inv M) (-act (inv M) q.2) q.1
  have hv:0<determinant (inv M):=det_inv_pos hd
  have hc:Continuous K:=change_cont continuous_const (by unfold act;fun_prop) continuous_fst (fun _=>hv.ne')
  have hi (q:Coeff×Plane):Pushes (inv M) (-act (inv M) q.2) q.1 (K q):=change_spec _ _ _ hv.ne'
  have hj:K (g,m)=s • Data.model u:=(hi _).unique he.inverse
  let A:=fun q:Coeff×Plane=>s⁻¹ • K q
  have ht:Tendsto A (𝓝 (g,m)) (𝓝 (Data.model u)):=by
    have hh:Continuous A:=by unfold A;fun_prop
    simpa only [A,hj,inv_smul_smul₀ hs.ne'] using hh.tendsto (g,m)
  apply ht.frequently
  refine hk.mono ?_;rintro q ⟨hz,hp,hq⟩
  have ha:vel (K q) 0=0:=by simpa only [add_neg_cancel,hz,act_zero] using (hi q).forward q.2
  have hb:tr (K q) 0=tr q.1 q.2:=by simpa only [add_neg_cancel] using ((hi q).eigenvalues q.2).1
  have hh:=hq.trans ((hi q).joined hv hq.target_mem)
  exact ⟨Hinge.zero_smul ha _,by unfold A;rw [smul_tr,hb];exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) hp,
    hh.trans (joined_scale hh.target_mem (inv_pos.mpr hs))⟩
lemma Border.plus (h:Border f g):∃ᶠk in 𝓝 (-g),k∈Hopf.plus ∧ JoinedIn U f k:=by
  apply (continuous_neg.tendsto g).frequently
  refine h.mono ?_;rintro k ⟨hz,hp,hh⟩
  exact ⟨⟨by rw [Node.neg_vel,hz,neg_zero],by rw [Node.neg_tr];exact neg_pos.mpr hp⟩,
    by simpa only [neg_neg] using Ascend.Basin.flipped_path _ hh⟩
def Known (f:Coeff):=Data.Visit f Data.porch
theorem Border.finish (h:Border f (Data.model u)) (hg:Data.Glow u):Known f:=by
  exact Data.Visit.all (Hopf.approaches_of_frequent hg.available h.plus) hg
lemma mark_positive (ht:tr g m=0) (hd:0<det g m) (hv:0<(jac g m).1.2):Hinge.Direct g m:=by
  have hh:Node.Focus (jac g m):=by
    rw [Node.Focus,trace_jac,determinant_jac,ht];linarith only [hd]
  exact fun p hn=>pos_of_mul_pos_right (hh.sign hn) hv.le
theorem Near.finish (h:Near f g m) (hr:Corners.Room g m) (ht:tr g m=0) (hd:Hinge.Direct g m)
    (hb:Blank g) (hp:0<Hinge.Pier.meter g m (1,0)):Known f:=by
  have hn:normal g≠0:=by
    intro he
    unfold Hinge.Pier.meter at hp
    rw [add_comm,incidence,he] at hp
    simp [wedge] at hp
  obtain ⟨u,hf⟩:=frame_weak hr ht hd hn
  obtain ⟨r,hq,he⟩:=hf.heat (show (1,0)≠(0:Plane) by simp)
  exact (hf.border h).finish ⟨hf.open' hr.low,pos_of_mul_pos_right (he ▸ hp) hq.le,hf.blank hb⟩
end Chambers.Portico
