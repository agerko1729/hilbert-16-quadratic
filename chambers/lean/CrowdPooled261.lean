import CrowdRestore261

open Set
noncomputable section
namespace Chambers.Fence.Crowd.Three
theorem paths : IsPathConnected pool := by
  have hc : Convex ℝ pool := by
    unfold pool
    repeat' first | apply Convex.prod | exact convex_Ioi _ | exact convex_Ioo _ _
  exact hc.isPathConnected ⟨(1,1,1,1,1,1/2),by norm_num [pool]⟩

theorem cont : ContinuousOn form pool := by
  intro p h
  obtain ⟨ha,hb,hc,hk,hz,hs⟩ := ordered h
  obtain ⟨hq,hq',hu,hr,hv,hd,ht⟩ := bounds h
  have hd' : F p+E p-A p+k p≠0 := by linarith only [ha,hb,hc,hk]
  have hA : Continuous A := by unfold A;fun_prop
  have hF : Continuous F := by unfold F;fun_prop
  have hE : Continuous E := by unfold E;fun_prop
  have hK : Continuous k := by unfold k;fun_prop
  have hZ : Continuous z := by unfold z;fun_prop
  have hQ : ContinuousAt q p := by unfold q;fun_prop
  have hU : ContinuousAt u p := by unfold u;fun_prop
  have hR : ContinuousAt rate p := by unfold rate;fun_prop
  have hC : ContinuousAt cap p := by
    have h₁ := (add_pos zero_lt_one hq).ne'
    have h₂ := hu.ne'
    have h₃ := (sq_pos_of_pos hr).ne'
    unfold cap;fun_prop
  have hD : ContinuousAt D p := by unfold D s;fun_prop
  apply ContinuousAt.continuousWithinAt
  unfold form arg Binest.Data.F Binest.Data.chart Binest.Data.C Binest.Data.D
    Binest.Data.E Binest.Data.J data Offset.Raw.make
  dsimp only;fun_prop

theorem linked {w v : Binest.Data} {t b : ℝ} (h : Sinks w t) (g : Sinks v b) :
    JoinedIn U (w.F t) (v.F b) :=
  ((paths.image' cont).joinedIn _ (recover h) _ (recover g)).mono (by
    rintro _ ⟨p,hp,rfl⟩;exact (sinks hp).regular)
end Chambers.Fence.Crowd.Three
